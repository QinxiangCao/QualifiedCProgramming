From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P066_1288D_minimax_problem_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
HoareFun ([ * i32; i32; i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as rep), ((_ as bi), (_ as bj)))))) =>
  (“ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as rep), ((_ as bi), (_ as bj)))))) (_ : unit) =>
  (EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )))
  F.
End solver.
Module feasible.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (rows: (@list (@list Z))),
ALL (old_bi: (@list (@option Z))),
ALL (old_bj: (@list (@option Z))),
HoareFun ([ * i32; i32; i32; i32;  * i32;  * i32;  * i32], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as x), ((_ as rep), ((_ as bi), (_ as bj))))))) =>
  (“ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )))
  (fun '((_ as a), ((_ as n), ((_ as m), ((_ as x), ((_ as rep), ((_ as bi), (_ as bj))))))) retval =>
(orp
  (EX (reps: (@list Z))  (i: Z)  (j: Z) ,
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 1) ”
  &&  “ (PairAtLeast rows x i j ) ”
  &&  (IntArray.full bi 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps ))
  (EX (reps_2: (@list Z)) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (retval = 0) ”
  &&  “ ~((FeasibleAtThreshold rows x )) ”
  &&  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 ))))
  F.
End feasible.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module feasible.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End feasible.
End FnPtrSpec.

(*----- Function feasible -----*)

Definition feasible_safety_wit_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (((Z.shiftl 1 m) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (((Z.shiftl 1 m) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1 )) ”
).

Definition feasible_safety_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (((Z.shiftl 1 m) - 1 ) <= INT_MAX) ”
.

Definition feasible_safety_wit_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((INT_MIN) <= ((Z.shiftl 1 m) - 1 )) ”
.

Definition feasible_safety_wit_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 m) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 m)) ”
  &&  “ (0 <= 1) ”
  &&  “ (m <= 31) ”
  &&  “ (0 <= m) ”
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 m) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 m)) ”
  &&  “ (0 <= 1) ”
  &&  “ (m <= 31) ”
  &&  “ (0 <= m) ”
).

Definition feasible_safety_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 m) <= ((2^31) - 1 )) ”
.

Definition feasible_safety_wit_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((-(2^31)) <= (Z.shiftl 1 m)) ”
.

Definition feasible_safety_wit_2_split_goal_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= 1) ”
.

Definition feasible_safety_wit_2_split_goal_4 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (m <= 31) ”
.

Definition feasible_safety_wit_2_split_goal_5 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= m) ”
.

Definition feasible_safety_wit_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_4 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "full" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_5 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "full" ) )) # Int  |-> ((Z.shiftl 1 m) - 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_6 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (s) ((-1)) (reps)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition feasible_safety_wit_7 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (s) ((-1)) (reps)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_8 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition feasible_safety_wit_9 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_10 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_11 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  ((( &( "mask" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_12 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "mask" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_13 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= m)) (PreH20 : (0 <= ((i * m ) + j ))) (PreH21 : (((i * m ) + j ) <= (n * m ))) (PreH22 : (0 <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Z) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps )) (PreH26 : (RowMaskPrefix rows x i j mask )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (((i * m ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * m ) + j )) ”
.

Definition feasible_safety_wit_14 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= m)) (PreH20 : (0 <= ((i * m ) + j ))) (PreH21 : (((i * m ) + j ) <= (n * m ))) (PreH22 : (0 <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Z) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps )) (PreH26 : (RowMaskPrefix rows x i j mask )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((i * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * m )) ”
.

Definition feasible_safety_wit_15 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 j) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 j)) ”
  &&  “ (0 <= 1) ”
  &&  “ (j <= 31) ”
  &&  “ (0 <= j) ”
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 j) <= ((2^31) - 1 )) ”
  &&  “ ((-(2^31)) <= (Z.shiftl 1 j)) ”
  &&  “ (0 <= 1) ”
  &&  “ (j <= 31) ”
  &&  “ (0 <= j) ”
).

Definition feasible_safety_wit_15_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.shiftl 1 j) <= ((2^31) - 1 )) ”
.

Definition feasible_safety_wit_15_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((-(2^31)) <= (Z.shiftl 1 j)) ”
.

Definition feasible_safety_wit_15_split_goal_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= 1) ”
.

Definition feasible_safety_wit_15_split_goal_4 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (j <= 31) ”
.

Definition feasible_safety_wit_15_split_goal_5 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= j) ”
.

Definition feasible_safety_wit_16 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_17 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> (Z.lor mask (Z.shiftl 1 j)))
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition feasible_safety_wit_18 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> (Z.lor mask (Z.shiftl 1 j)))
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_19 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition feasible_safety_wit_20 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_21 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= m)) (PreH20 : (0 <= ((i * m ) + j ))) (PreH21 : (((i * m ) + j ) <= (n * m ))) (PreH22 : (0 <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Z) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps )) (PreH26 : (RowMaskPrefix rows x i j mask )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "mask" ) )) # Int  |-> mask)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_22 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (mask) (i) (reps)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_23 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (mask) (i) (reps)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_24 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_25 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_26 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  ((( &( "s" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_27 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_28 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) >= 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((( &( "u" ) )) # Int  |->_)
  **  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_29 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_30 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
|--
  “ (((Znth s reps 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth s reps 0) + 1 )) ”
.

Definition feasible_safety_wit_31 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_32 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
|--
  “ (((Znth u reps 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth u reps 0) + 1 )) ”
.

Definition feasible_safety_wit_33 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_34 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |-> ((Znth u reps 0) + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_35 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition feasible_safety_wit_36 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_37 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) < 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition feasible_safety_wit_38 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) < 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_39 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth u reps 0) < 0)) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= full_2)) (PreH19 : (0 <= u)) (PreH20 : (u <= (full_2 + 1 ))) (PreH21 : (((@Zlength Z) (reps)) = 256)) (PreH22 : (0 <= (Znth s reps 0))) (PreH23 : ((Znth s reps 0) < n)) (PreH24 : (RepresentativePrefix rows x m n reps )) (PreH25 : (NoCoverPrefix reps full_2 s u )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition feasible_safety_wit_40 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth u reps 0) < 0)) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= full_2)) (PreH19 : (0 <= u)) (PreH20 : (u <= (full_2 + 1 ))) (PreH21 : (((@Zlength Z) (reps)) = 256)) (PreH22 : (0 <= (Znth s reps 0))) (PreH23 : ((Znth s reps 0) < n)) (PreH24 : (RepresentativePrefix rows x m n reps )) (PreH25 : (NoCoverPrefix reps full_2 s u )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_41 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) <> full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((u + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (u + 1 )) ”
.

Definition feasible_safety_wit_42 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) <> full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "u" ) )) # Int  |-> u)
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_43 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "full" ) )) # Int  |-> full_2)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (((Z.shiftl 1 m) - 1 ) = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (((Z.shiftl 1 m) - 1 ) <= 255) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (((Z.shiftl 1 m) - 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q reps 0) = (-1))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (rep: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : (1 <= m)) (PreH5 : (m <= 8)) (PreH6 : (0 <= x)) (PreH7 : (x <= 1000000000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)),
  (IntArray.full_shape rep 256 )
|--
  EX (reps: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (0 <= ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (((Z.shiftl 1 m) - 1 ) <= 255) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (((Z.shiftl 1 m) - 1 ) + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> ((Znth q reps 0) = (-1))) ”
  &&  (IntArray.full rep 256 reps )
).

Definition feasible_entail_wit_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (s) ((-1)) (reps)) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (s + 1 ))) -> ((Znth q reps_2 0) = (-1))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < (s + 1 ))) -> ((Znth q ((@replace_Znth Z) (s) ((-1)) (reps)) 0) = (-1))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (s) ((-1)) (reps)))) = 256) ”
  &&  emp
).

Definition feasible_entail_wit_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  forall (q : Z), (((0 <= q) /\ (q < (s + 1 ))) -> ((Znth q ((@replace_Znth Z) (s) ((-1)) (reps)) 0) = (-1)))
.

Definition feasible_entail_wit_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (((@Zlength Z) (((@replace_Znth Z) (s) ((-1)) (reps)))) = 256)
.

Definition feasible_entail_wit_3 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m 0 reps_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < 0))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < 0))) ”
  &&  “ (RepresentativePrefix rows x m 0 reps ) ”
  &&  emp
).

Definition feasible_entail_wit_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < 0)))
.

Definition feasible_entail_wit_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (RepresentativePrefix rows x m 0 reps )
.

Definition feasible_entail_wit_4 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= ((i * m ) + 0 )) ”
  &&  “ (((i * m ) + 0 ) <= (n * m )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= full_2) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps_2 ) ”
  &&  “ (RowMaskPrefix rows x i 0 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < i))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  TT && emp 
|--
  “ (RowMaskPrefix rows x i 0 0 ) ”
  &&  “ (((i * m ) + 0 ) <= (n * m )) ”
  &&  emp
).

Definition feasible_entail_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (RowMaskPrefix rows x i 0 0 )
.

Definition feasible_entail_wit_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((i * m ) + 0 ) <= (n * m ))
.

Definition feasible_entail_wit_5_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (0 <= ((i * m ) + (j + 1 ) )) ”
  &&  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
  &&  “ (0 <= (Z.lor mask (Z.shiftl 1 j))) ”
  &&  “ ((Z.lor mask (Z.shiftl 1 j)) <= full_2) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps_2 ) ”
  &&  “ (RowMaskPrefix rows x i (j + 1 ) (Z.lor mask (Z.shiftl 1 j)) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < i))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (RowMaskPrefix rows x i (j + 1 ) (Z.lor mask (Z.shiftl 1 j)) ) ”
  &&  “ ((Z.lor mask (Z.shiftl 1 j)) <= ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= (Z.lor mask (Z.shiftl 1 j))) ”
  &&  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
  &&  (IntArray2.full a n m rows )
).

Definition feasible_entail_wit_5_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (RowMaskPrefix rows x i (j + 1 ) (Z.lor mask (Z.shiftl 1 j)) ) ”
.

Definition feasible_entail_wit_5_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ ((Z.lor mask (Z.shiftl 1 j)) <= ((Z.shiftl 1 m) - 1 )) ”
.

Definition feasible_entail_wit_5_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (0 <= (Z.lor mask (Z.shiftl 1 j))) ”
.

Definition feasible_entail_wit_5_1_split_goal_4 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
.

Definition feasible_entail_wit_5_1_split_goal_spatial :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  (IntArray2.full a n m rows )
.

Definition feasible_entail_wit_5_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH2 : (j < m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= m) ”
  &&  “ (0 <= ((i * m ) + (j + 1 ) )) ”
  &&  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask <= full_2) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps_2 ) ”
  &&  “ (RowMaskPrefix rows x i (j + 1 ) mask ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < i))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (RowMaskPrefix rows x i (j + 1 ) mask ) ”
  &&  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
  &&  (IntArray2.full a n m rows )
).

Definition feasible_entail_wit_5_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (RowMaskPrefix rows x i (j + 1 ) mask ) ”
.

Definition feasible_entail_wit_5_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  “ (((i * m ) + (j + 1 ) ) <= (n * m )) ”
.

Definition feasible_entail_wit_5_2_split_goal_spatial :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (j) ((Znth i rows inhabitant)) (0)) < x)) (PreH4 : (j < m)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (0 <= x)) (PreH11 : (x <= 1000000000)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH15 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH16 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH17 : (0 <= full_2)) (PreH18 : (full_2 <= 255)) (PreH19 : (0 <= i)) (PreH20 : (i < n)) (PreH21 : (0 <= j)) (PreH22 : (j <= m)) (PreH23 : (0 <= ((i * m ) + j ))) (PreH24 : (((i * m ) + j ) <= (n * m ))) (PreH25 : (0 <= mask)) (PreH26 : (mask <= full_2)) (PreH27 : (((@Zlength Z) (reps)) = 256)) (PreH28 : (RepresentativePrefix rows x m i reps )) (PreH29 : (RowMaskPrefix rows x i j mask )) (PreH30 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
|--
  (IntArray2.full a n m rows )
.

Definition feasible_entail_wit_6_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 ((@replace_Znth Z) (mask) (i) (reps)) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m (i + 1 ) reps_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < (i + 1 )))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q ((@replace_Znth Z) (mask) (i) (reps)) 0)) /\ ((Znth q ((@replace_Znth Z) (mask) (i) (reps)) 0) < (i + 1 )))) ”
  &&  “ (RepresentativePrefix rows x m (i + 1 ) ((@replace_Znth Z) (mask) (i) (reps)) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (mask) (i) (reps)))) = 256) ”
  &&  emp
).

Definition feasible_entail_wit_6_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q ((@replace_Znth Z) (mask) (i) (reps)) 0)) /\ ((Znth q ((@replace_Znth Z) (mask) (i) (reps)) 0) < (i + 1 ))))
.

Definition feasible_entail_wit_6_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (RepresentativePrefix rows x m (i + 1 ) ((@replace_Znth Z) (mask) (i) (reps)) )
.

Definition feasible_entail_wit_6_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (((@Zlength Z) (((@replace_Znth Z) (mask) (i) (reps)))) = 256)
.

Definition feasible_entail_wit_6_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m (i + 1 ) reps_2 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < (i + 1 )))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < (i + 1 )))) ”
  &&  “ (RepresentativePrefix rows x m (i + 1 ) reps ) ”
  &&  emp
).

Definition feasible_entail_wit_6_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < (i + 1 ))))
.

Definition feasible_entail_wit_6_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) >= 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (RepresentativePrefix rows x m (i + 1 ) reps )
.

Definition feasible_entail_wit_7 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 0 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) 0 0 ) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  emp
).

Definition feasible_entail_wit_7_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))
.

Definition feasible_entail_wit_7_split_goal_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) 0 0 )
.

Definition feasible_entail_wit_7_split_goal_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m i reps )) (PreH20 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (RepresentativePrefix rows x m n reps )
.

Definition feasible_entail_wit_8 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) >= 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (0 <= (Znth s reps_2 0)) ”
  &&  “ ((Znth s reps_2 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 s 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_entail_wit_9_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 (s + 1 ) 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) (s + 1 ) 0 ) ”
  &&  emp
).

Definition feasible_entail_wit_9_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) (s + 1 ) 0 )
.

Definition feasible_entail_wit_9_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) < 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 (s + 1 ) 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) < 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) (s + 1 ) 0 ) ”
  &&  emp
).

Definition feasible_entail_wit_9_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth s reps 0) < 0)) (PreH2 : (s <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= (full_2 + 1 ))) (PreH19 : (((@Zlength Z) (reps)) = 256)) (PreH20 : (RepresentativePrefix rows x m n reps )) (PreH21 : (NoCoverPrefix reps full_2 s 0 )) (PreH22 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) (s + 1 ) 0 )
.

Definition feasible_entail_wit_10_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth u reps 0) < 0)) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= full_2)) (PreH19 : (0 <= u)) (PreH20 : (u <= (full_2 + 1 ))) (PreH21 : (((@Zlength Z) (reps)) = 256)) (PreH22 : (0 <= (Znth s reps 0))) (PreH23 : ((Znth s reps 0) < n)) (PreH24 : (RepresentativePrefix rows x m n reps )) (PreH25 : (NoCoverPrefix reps full_2 s u )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (0 <= (Znth s reps_2 0)) ”
  &&  “ ((Znth s reps_2 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 s (u + 1 ) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth u reps 0) < 0)) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= full_2)) (PreH19 : (0 <= u)) (PreH20 : (u <= (full_2 + 1 ))) (PreH21 : (((@Zlength Z) (reps)) = 256)) (PreH22 : (0 <= (Znth s reps 0))) (PreH23 : ((Znth s reps 0) < n)) (PreH24 : (RepresentativePrefix rows x m n reps )) (PreH25 : (NoCoverPrefix reps full_2 s u )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) s (u + 1 ) ) ”
  &&  emp
).

Definition feasible_entail_wit_10_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth u reps 0) < 0)) (PreH2 : (u <= full_2)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= s)) (PreH18 : (s <= full_2)) (PreH19 : (0 <= u)) (PreH20 : (u <= (full_2 + 1 ))) (PreH21 : (((@Zlength Z) (reps)) = 256)) (PreH22 : (0 <= (Znth s reps 0))) (PreH23 : ((Znth s reps 0) < n)) (PreH24 : (RepresentativePrefix rows x m n reps )) (PreH25 : (NoCoverPrefix reps full_2 s u )) (PreH26 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) s (u + 1 ) )
.

Definition feasible_entail_wit_10_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) <> full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= (u + 1 )) ”
  &&  “ ((u + 1 ) <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (0 <= (Znth s reps_2 0)) ”
  &&  “ ((Znth s reps_2 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps_2 ) ”
  &&  “ (NoCoverPrefix reps_2 full_2 s (u + 1 ) ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps_2 0)) /\ ((Znth q reps_2 0) < n))) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) <> full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  TT && emp 
|--
  “ (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) s (u + 1 ) ) ”
  &&  emp
).

Definition feasible_entail_wit_10_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) <> full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (NoCoverPrefix reps ((Z.shiftl 1 m) - 1 ) s (u + 1 ) )
.

Definition feasible_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (reps_2: (@list Z)) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (0 = 0) ”
  &&  “ ~((FeasibleAtThreshold rows x )) ”
  &&  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  TT && emp 
|--
  “ ~((FeasibleAtThreshold rows x )) ”
  &&  emp
).

Definition feasible_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s > full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ~((FeasibleAtThreshold rows x ))
.

Definition feasible_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |-> ((Znth u reps 0) + 1 ))
  **  (IntArray2.full a n m rows )
|--
  EX (reps_2: (@list Z))  (i: Z)  (j: Z) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (1 = 1) ”
  &&  “ (PairAtLeast rows x i j ) ”
  &&  (IntArray.full bi 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
) \/
(
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (n: Z) (m: Z) (x: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (((Znth u reps 0) + 1 ) <= INT_MAX)) (PreH2 : (((Znth s reps 0) + 1 ) <= INT_MAX)) (PreH3 : (((Znth u reps 0) + 1 ) >= INT_MIN)) (PreH4 : (((Znth s reps 0) + 1 ) >= INT_MIN)) (PreH5 : ((Z.lor s u) = full_2)) (PreH6 : ((Znth u reps 0) >= 0)) (PreH7 : (u <= full_2)) (PreH8 : (Pre rows )) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (0 <= x)) (PreH14 : (x <= 1000000000)) (PreH15 : (n = ((@Zlength (@list Z)) (rows)))) (PreH16 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH17 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH18 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH19 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH20 : (0 <= full_2)) (PreH21 : (full_2 <= 255)) (PreH22 : (0 <= s)) (PreH23 : (s <= full_2)) (PreH24 : (0 <= u)) (PreH25 : (u <= (full_2 + 1 ))) (PreH26 : (((@Zlength Z) (reps)) = 256)) (PreH27 : (0 <= (Znth s reps 0))) (PreH28 : ((Znth s reps 0) < n)) (PreH29 : (RepresentativePrefix rows x m n reps )) (PreH30 : (NoCoverPrefix reps full_2 s u )) (PreH31 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |-> ((Znth u reps 0) + 1 ))
|--
  EX (i: Z)  (j: Z) ,
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (PairAtLeast rows x i j ) ”
  &&  (IntArray.full bi 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
).

Definition feasible_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (s <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < s)) -> ((Znth q reps 0) = (-1))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rep s 0 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (j < m)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= m)) (PreH20 : (0 <= ((i * m ) + j ))) (PreH21 : (((i * m ) + j ) <= (n * m ))) (PreH22 : (0 <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Z) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps )) (PreH26 : (RowMaskPrefix rows x i j mask )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (j < m) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= ((i * m ) + j )) ”
  &&  “ (((i * m ) + j ) <= (n * m )) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask <= full_2) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps ) ”
  &&  “ (RowMaskPrefix rows x i j mask ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i))) ”
  &&  (((a + (((i * m ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i rows inhabitant)) (0)))
  **  (IntArray.missing_i (a + ((i * m ) * sizeof(INT))) j 0 m (Znth i rows inhabitant) )
  **  (IntArray2.missing_i a i 0 n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= m)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= j)) (PreH19 : (j <= m)) (PreH20 : (0 <= ((i * m ) + j ))) (PreH21 : (((i * m ) + j ) <= (n * m ))) (PreH22 : (0 <= mask)) (PreH23 : (mask <= full_2)) (PreH24 : (((@Zlength Z) (reps)) = 256)) (PreH25 : (RepresentativePrefix rows x m i reps )) (PreH26 : (RowMaskPrefix rows x i j mask )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (j >= m) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= ((i * m ) + j )) ”
  &&  “ (((i * m ) + j ) <= (n * m )) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask <= full_2) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps ) ”
  &&  “ (RowMaskPrefix rows x i j mask ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i))) ”
  &&  (((rep + (mask * sizeof(INT)))) # Int  |-> (Znth mask reps 0))
  **  (IntArray.missing_i rep mask 0 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (i: Z) (j: Z) (mask: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth mask reps 0) < 0)) (PreH2 : (j >= m)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (0 <= x)) (PreH9 : (x <= 1000000000)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH13 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH14 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH15 : (0 <= full_2)) (PreH16 : (full_2 <= 255)) (PreH17 : (0 <= i)) (PreH18 : (i < n)) (PreH19 : (0 <= j)) (PreH20 : (j <= m)) (PreH21 : (0 <= ((i * m ) + j ))) (PreH22 : (((i * m ) + j ) <= (n * m ))) (PreH23 : (0 <= mask)) (PreH24 : (mask <= full_2)) (PreH25 : (((@Zlength Z) (reps)) = 256)) (PreH26 : (RepresentativePrefix rows x m i reps )) (PreH27 : (RowMaskPrefix rows x i j mask )) (PreH28 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Znth mask reps 0) < 0) ”
  &&  “ (j >= m) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= m) ”
  &&  “ (0 <= ((i * m ) + j )) ”
  &&  “ (((i * m ) + j ) <= (n * m )) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask <= full_2) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (RepresentativePrefix rows x m i reps ) ”
  &&  “ (RowMaskPrefix rows x i j mask ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < i))) ”
  &&  (((rep + (mask * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i rep mask 0 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z)  `(Inhabited (@list Z)) (PreH1 : (s <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= (full_2 + 1 ))) (PreH18 : (((@Zlength Z) (reps)) = 256)) (PreH19 : (RepresentativePrefix rows x m n reps )) (PreH20 : (NoCoverPrefix reps full_2 s 0 )) (PreH21 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (s <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  “ (NoCoverPrefix reps full_2 s 0 ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int  |-> (Znth s reps 0))
  **  (IntArray.missing_i rep s 0 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : (u <= full_2)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (0 <= x)) (PreH8 : (x <= 1000000000)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH12 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH13 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH14 : (0 <= full_2)) (PreH15 : (full_2 <= 255)) (PreH16 : (0 <= s)) (PreH17 : (s <= full_2)) (PreH18 : (0 <= u)) (PreH19 : (u <= (full_2 + 1 ))) (PreH20 : (((@Zlength Z) (reps)) = 256)) (PreH21 : (0 <= (Znth s reps 0))) (PreH22 : ((Znth s reps 0) < n)) (PreH23 : (RepresentativePrefix rows x m n reps )) (PreH24 : (NoCoverPrefix reps full_2 s u )) (PreH25 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ (u <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (0 <= (Znth s reps 0)) ”
  &&  “ ((Znth s reps 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  “ (NoCoverPrefix reps full_2 s u ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  (((rep + (u * sizeof(INT)))) # Int  |-> (Znth u reps 0))
  **  (IntArray.missing_i rep u 0 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
.

Definition feasible_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
  **  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  “ ((Z.lor s u) = full_2) ”
  &&  “ ((Znth u reps 0) >= 0) ”
  &&  “ (u <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (0 <= (Znth s reps 0)) ”
  &&  “ ((Znth s reps 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  “ (NoCoverPrefix reps full_2 s u ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
  **  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
.

Definition feasible_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
  **  (IntArray.full rep 256 reps )
  **  (IntArray2.full a n m rows )
|--
  “ ((Z.lor s u) = full_2) ”
  &&  “ ((Znth u reps 0) >= 0) ”
  &&  “ (u <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (0 <= (Znth s reps 0)) ”
  &&  “ ((Znth s reps 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  “ (NoCoverPrefix reps full_2 s u ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  (((rep + (s * sizeof(INT)))) # Int  |-> (Znth s reps 0))
  **  (IntArray.missing_i rep s 0 256 reps )
  **  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
  **  (IntArray2.full a n m rows )
.

Definition feasible_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (a: Z) (n: Z) (m: Z) (x: Z) (rep: Z) (bi: Z) (bj: Z) (reps: (@list Z)) (full_2: Z) (s: Z) (u: Z)  `(Inhabited (@list Z)) (PreH1 : ((Z.lor s u) = full_2)) (PreH2 : ((Znth u reps 0) >= 0)) (PreH3 : (u <= full_2)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (0 <= x)) (PreH10 : (x <= 1000000000)) (PreH11 : (n = ((@Zlength (@list Z)) (rows)))) (PreH12 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH13 : (((@Zlength (@option Z)) (old_bi)) = 1)) (PreH14 : (((@Zlength (@option Z)) (old_bj)) = 1)) (PreH15 : (full_2 = ((Z.shiftl 1 m) - 1 ))) (PreH16 : (0 <= full_2)) (PreH17 : (full_2 <= 255)) (PreH18 : (0 <= s)) (PreH19 : (s <= full_2)) (PreH20 : (0 <= u)) (PreH21 : (u <= (full_2 + 1 ))) (PreH22 : (((@Zlength Z) (reps)) = 256)) (PreH23 : (0 <= (Znth s reps 0))) (PreH24 : ((Znth s reps 0) < n)) (PreH25 : (RepresentativePrefix rows x m n reps )) (PreH26 : (NoCoverPrefix reps full_2 s u )) (PreH27 : forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n)))),
  (IntArray.full rep 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |->_)
  **  (IntArray2.full a n m rows )
|--
  “ ((Z.lor s u) = full_2) ”
  &&  “ ((Znth u reps 0) >= 0) ”
  &&  “ (u <= full_2) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= 1000000000) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (old_bi)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (old_bj)) = 1) ”
  &&  “ (full_2 = ((Z.shiftl 1 m) - 1 )) ”
  &&  “ (0 <= full_2) ”
  &&  “ (full_2 <= 255) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= full_2) ”
  &&  “ (0 <= u) ”
  &&  “ (u <= (full_2 + 1 )) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (0 <= (Znth s reps 0)) ”
  &&  “ ((Znth s reps 0) < n) ”
  &&  “ (RepresentativePrefix rows x m n reps ) ”
  &&  “ (NoCoverPrefix reps full_2 s u ) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q <= full_2)) -> (((-1) <= (Znth q reps 0)) /\ ((Znth q reps 0) < n))) ”
  &&  (((rep + (u * sizeof(INT)))) # Int  |-> (Znth u reps 0))
  **  (IntArray.missing_i rep u 0 256 reps )
  **  ((bi) # Int  |-> ((Znth s reps 0) + 1 ))
  **  ((bj) # Int  |->_)
  **  (IntArray2.full a n m rows )
.

Definition feasible_which_implies_wit_1 :=
(
forall (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (bi: Z) (bj: Z) ,
  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
) \/
(
forall (old_bi: (@list (@option Z))) (old_bj: (@list (@option Z))) (bi: Z) (bj: Z) ,
  (IntArray.mixed_full bi 1 old_bi )
  **  (IntArray.mixed_full bj 1 old_bj )
|--
  EX (x: Z)  (x_2: Z) ,
  ((bj) # Int  |-> x_2)
  **  ((bi) # Int  |-> x)
).

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (rows)))) (PreH7 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition solver_safety_wit_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (rows)))) (PreH7 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (rows)))) (PreH7 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
  **  ((( &( "hi" ) )) # Int  |-> 1000000000)
  **  ((( &( "lo" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((INT_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition solver_safety_wit_5 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((((hi - lo ) + 1 ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((hi - lo ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((hi - lo ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (hi - lo )) ”
.

Definition solver_safety_wit_8 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "mid" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ False ”
.

Definition solver_safety_wit_11 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ False ”
.

Definition solver_safety_wit_12 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
) \/
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
).

Definition solver_safety_wit_12_split_goal_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT_MAX) ”
.

Definition solver_safety_wit_12_split_goal_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((INT_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_14 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo >= hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH2 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH3 : (lo = 0)) (PreH4 : (lo >= hi)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH13 : (0 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= 1000000000)) (PreH16 : (0 <= cur_i)) (PreH17 : (cur_i < n)) (PreH18 : (0 <= cur_j)) (PreH19 : (cur_j < n)) (PreH20 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (rows)))) (PreH7 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  ((bi) # Int  |-> 1)
  **  ((bj) # Int  |-> 1)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
|--
  EX (cur_i: Z)  (cur_j: Z) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows 0 1000000000 cur_i cur_j ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= INT_MAX)) (PreH2 : (1 >= INT_MIN)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH7 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength (@list Z)) (rows)))) (PreH9 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  ((bi) # Int  |-> 1)
  **  ((bj) # Int  |-> 1)
  **  (IntArray.full_shape rep 256 )
|--
  EX (cur_i: Z)  (cur_j: Z) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ (1000000000 <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows 0 1000000000 cur_i cur_j ) ”
  &&  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
).

Definition solver_entail_wit_2_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  EX (reps_2: (@list Z)) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (retval = 0) ”
  &&  “ ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_entail_wit_2_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 0) ”
  &&  “ ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_entail_wit_3_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 1) ”
  &&  “ (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j ) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_entail_wit_3_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  EX (reps_2: (@list Z))  (i: Z)  (j: Z) ,
  “ (((@Zlength Z) (reps_2)) = 256) ”
  &&  “ (retval = 1) ”
  &&  “ (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j ) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps_2 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  ((bi) # Int  |-> (Znth 0 ((@cons Z) ((i + 1 )) ((@nil Z))) 0))
  **  ((bj) # Int  |-> (Znth 0 ((@cons Z) ((j + 1 )) ((@nil Z))) 0))
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
|--
  EX (cur_i_2: Z)  (cur_j_2: Z) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i_2) ”
  &&  “ (cur_i_2 < n) ”
  &&  “ (0 <= cur_j_2) ”
  &&  “ (cur_j_2 < n) ”
  &&  “ (SolverSearchMeaning rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) hi cur_i_2 cur_j_2 ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i_2 + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j_2 + 1 )) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((Znth 0 ((@cons Z) ((j + 1 )) ((@nil Z))) 0) <= INT_MAX)) (PreH2 : ((Znth 0 ((@cons Z) ((i + 1 )) ((@nil Z))) 0) <= INT_MAX)) (PreH3 : ((Znth 0 ((@cons Z) ((j + 1 )) ((@nil Z))) 0) >= INT_MIN)) (PreH4 : ((Znth 0 ((@cons Z) ((i + 1 )) ((@nil Z))) 0) >= INT_MIN)) (PreH5 : (((@Zlength Z) (reps)) = 256)) (PreH6 : (retval = 1)) (PreH7 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH8 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH9 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH10 : (lo < hi)) (PreH11 : (Pre rows )) (PreH12 : (1 <= n)) (PreH13 : (n <= 300000)) (PreH14 : (1 <= m)) (PreH15 : (m <= 8)) (PreH16 : (n = ((@Zlength (@list Z)) (rows)))) (PreH17 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH19 : (0 <= lo)) (PreH20 : (lo <= hi)) (PreH21 : (hi <= 1000000000)) (PreH22 : (0 <= cur_i)) (PreH23 : (cur_i < n)) (PreH24 : (0 <= cur_j)) (PreH25 : (cur_j < n)) (PreH26 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH27 : (retval <> 0)),
  ((bi) # Int  |-> (Znth 0 ((@cons Z) ((i + 1 )) ((@nil Z))) 0))
  **  ((bj) # Int  |-> (Znth 0 ((@cons Z) ((j + 1 )) ((@nil Z))) 0))
  **  (IntArray.full rep 256 reps )
|--
  EX (cur_i_2: Z)  (cur_j_2: Z) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i_2) ”
  &&  “ (cur_i_2 < n) ”
  &&  “ (0 <= cur_j_2) ”
  &&  “ (cur_j_2 < n) ”
  &&  “ (SolverSearchMeaning rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) hi cur_i_2 cur_j_2 ) ”
  &&  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i_2 + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j_2 + 1 )) ((@nil Z))) )
).

Definition solver_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  EX (cur_i_2: Z)  (cur_j_2: Z) ,
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 1000000000) ”
  &&  “ (0 <= cur_i_2) ”
  &&  “ (cur_i_2 < n) ”
  &&  “ (0 <= cur_j_2) ”
  &&  “ (cur_j_2 < n) ”
  &&  “ (SolverSearchMeaning rows lo ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) cur_i_2 cur_j_2 ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i_2 + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j_2 + 1 )) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (rep: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.full rep 256 reps )
|--
  EX (cur_i_2: Z)  (cur_j_2: Z) ,
  “ (((@cons Z) ((cur_j + 1 )) ((@nil Z))) = ((@cons Z) ((cur_j_2 + 1 )) ((@nil Z)))) ”
  &&  “ (((@cons Z) ((cur_i + 1 )) ((@nil Z))) = ((@cons Z) ((cur_i_2 + 1 )) ((@nil Z)))) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 1000000000) ”
  &&  “ (0 <= cur_i_2) ”
  &&  “ (cur_i_2 < n) ”
  &&  “ (0 <= cur_j_2) ”
  &&  “ (cur_j_2 < n) ”
  &&  “ (SolverSearchMeaning rows lo ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) cur_i_2 cur_j_2 ) ”
  &&  (IntArray.full_shape rep 256 )
).

Definition solver_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows 0 i j )) (PreH4 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH6 : (lo = 0)) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows )) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (@list Z)) (rows)))) (PreH14 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH16 : (0 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : (0 <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : (0 <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.full bi 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
|--
  EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (rep: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows 0 i j )) (PreH4 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH6 : (lo = 0)) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows )) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (@list Z)) (rows)))) (PreH14 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH16 : (0 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : (0 <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : (0 <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.full rep 256 reps )
|--
  EX (out: (Z * Z)) ,
  “ (((@cons Z) ((j + 1 )) ((@nil Z))) = ((@cons Z) (((@snd Z Z) (out))) ((@nil Z)))) ”
  &&  “ (((@cons Z) ((i + 1 )) ((@nil Z))) = ((@cons Z) (((@fst Z Z) (out))) ((@nil Z)))) ”
  &&  “ (Spec rows out ) ”
  &&  (IntArray.full_shape rep 256 )
).

Definition solver_return_wit_2 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows 0 ))) (PreH4 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH6 : (lo = 0)) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows )) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (@list Z)) (rows)))) (PreH14 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH16 : (0 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : (0 <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : (0 <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
|--
  EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows 0 ))) (PreH4 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH6 : (lo = 0)) (PreH7 : (lo >= hi)) (PreH8 : (Pre rows )) (PreH9 : (1 <= n)) (PreH10 : (n <= 300000)) (PreH11 : (1 <= m)) (PreH12 : (m <= 8)) (PreH13 : (n = ((@Zlength (@list Z)) (rows)))) (PreH14 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH16 : (0 <= lo)) (PreH17 : (lo <= hi)) (PreH18 : (hi <= 1000000000)) (PreH19 : (0 <= cur_i)) (PreH20 : (cur_i < n)) (PreH21 : (0 <= cur_j)) (PreH22 : (cur_j < n)) (PreH23 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
  **  (IntArray.full rep 256 reps )
|--
  EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )
).

Definition solver_return_wit_3 :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo <> 0)) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (@list Z)) (rows)))) (PreH9 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : (0 <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : (0 <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  EX (out: (Z * Z)) ,
  “ (Spec rows out ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) (((@fst Z Z) (out))) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) (((@snd Z Z) (out))) ((@nil Z))) )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (m: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo <> 0)) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (@list Z)) (rows)))) (PreH9 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : (0 <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : (0 <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  TT && emp 
|--
  EX (out: (Z * Z)) ,
  “ (((@cons Z) ((cur_j + 1 )) ((@nil Z))) = ((@cons Z) (((@snd Z Z) (out))) ((@nil Z)))) ”
  &&  “ (((@cons Z) ((cur_i + 1 )) ((@nil Z))) = ((@cons Z) (((@fst Z Z) (out))) ((@nil Z)))) ”
  &&  “ (Spec rows out ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z)  `(Inhabited (@list Z)) (PreH1 : (Pre rows )) (PreH2 : (1 <= n)) (PreH3 : (n <= 300000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8)))) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength (@list Z)) (rows)))) (PreH7 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))),
  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
|--
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= m) /\ (m <= 8))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
.

Definition solver_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo < hi)) (PreH2 : (Pre rows )) (PreH3 : (1 <= n)) (PreH4 : (n <= 300000)) (PreH5 : (1 <= m)) (PreH6 : (m <= 8)) (PreH7 : (n = ((@Zlength (@list Z)) (rows)))) (PreH8 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH10 : (0 <= lo)) (PreH11 : (lo <= hi)) (PreH12 : (hi <= 1000000000)) (PreH13 : (0 <= cur_i)) (PreH14 : (cur_i < n)) (PreH15 : (0 <= cur_j)) (PreH16 : (cur_j < n)) (PreH17 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_partial_solve_wit_3_pure :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH2 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH3 : (lo < hi)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH12 : (0 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 1000000000)) (PreH15 : (0 <= cur_i)) (PreH16 : (cur_i < n)) (PreH17 : (0 <= cur_j)) (PreH18 : (cur_j < n)) (PreH19 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows )) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (@list Z)) (rows)))) (PreH20 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH22 : (0 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : (0 <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : (0 <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
).

Definition solver_partial_solve_wit_3_pure_split_goal_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows )) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (@list Z)) (rows)))) (PreH20 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH22 : (0 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : (0 <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : (0 <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition solver_partial_solve_wit_3_pure_split_goal_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH12 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH13 : (lo < hi)) (PreH14 : (Pre rows )) (PreH15 : (1 <= n)) (PreH16 : (n <= 300000)) (PreH17 : (1 <= m)) (PreH18 : (m <= 8)) (PreH19 : (n = ((@Zlength (@list Z)) (rows)))) (PreH20 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH22 : (0 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 1000000000)) (PreH25 : (0 <= cur_i)) (PreH26 : (cur_i < n)) (PreH27 : (0 <= cur_j)) (PreH28 : (cur_j < n)) (PreH29 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
.

Definition solver_partial_solve_wit_3_aux :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH2 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH3 : (lo < hi)) (PreH4 : (Pre rows )) (PreH5 : (1 <= n)) (PreH6 : (n <= 300000)) (PreH7 : (1 <= m)) (PreH8 : (m <= 8)) (PreH9 : (n = ((@Zlength (@list Z)) (rows)))) (PreH10 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH12 : (0 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 1000000000)) (PreH15 : (0 <= cur_i)) (PreH16 : (cur_i < n)) (PreH17 : (0 <= cur_j)) (PreH18 : (cur_j < n)) (PreH19 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_partial_solve_wit_3 := solver_partial_solve_wit_3_pure -> solver_partial_solve_wit_3_aux.

Definition solver_partial_solve_wit_4_pure :=
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((cur_j + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((cur_i + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((j + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((i + 1 )) ((@nil Z))))) = 1) ”
) \/
(
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength Z) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH14 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows )) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (@list Z)) (rows)))) (PreH23 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : (0 <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : (0 <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH33 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((i + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((j + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((cur_i + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((cur_j + 1 )) ((@nil Z))))) = 1) ”
).

Definition solver_partial_solve_wit_4_pure_split_goal_1 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength Z) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH14 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows )) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (@list Z)) (rows)))) (PreH23 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : (0 <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : (0 <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH33 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((i + 1 )) ((@nil Z))))) = 1) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_2 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength Z) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH14 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows )) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (@list Z)) (rows)))) (PreH23 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : (0 <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : (0 <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH33 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((j + 1 )) ((@nil Z))))) = 1) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_3 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength Z) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH14 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows )) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (@list Z)) (rows)))) (PreH23 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : (0 <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : (0 <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH33 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((cur_i + 1 )) ((@nil Z))))) = 1) ”
.

Definition solver_partial_solve_wit_4_pure_split_goal_4 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (hi <= INT_MAX)) (PreH2 : (lo <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT_MAX)) (PreH6 : (hi >= INT_MIN)) (PreH7 : (lo >= INT_MIN)) (PreH8 : (m >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT_MIN)) (PreH11 : (((@Zlength Z) (reps)) = 256)) (PreH12 : (retval = 1)) (PreH13 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH14 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH15 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH16 : (lo < hi)) (PreH17 : (Pre rows )) (PreH18 : (1 <= n)) (PreH19 : (n <= 300000)) (PreH20 : (1 <= m)) (PreH21 : (m <= 8)) (PreH22 : (n = ((@Zlength (@list Z)) (rows)))) (PreH23 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH25 : (0 <= lo)) (PreH26 : (lo <= hi)) (PreH27 : (hi <= 1000000000)) (PreH28 : (0 <= cur_i)) (PreH29 : (cur_i < n)) (PreH30 : (0 <= cur_j)) (PreH31 : (cur_j < n)) (PreH32 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH33 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  ((( &( "mid" ) )) # Int  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "rep" ) )) # Ptr  |-> rep)
  **  ((( &( "bi" ) )) # Ptr  |-> bi)
  **  ((( &( "bj" ) )) # Ptr  |-> bj)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((cur_j + 1 )) ((@nil Z))))) = 1) ”
.

Definition solver_partial_solve_wit_4_aux :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z)) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 1)) (PreH3 : (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j )) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval <> 0)),
  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (((@cons Z) ((i + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((j + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((cur_i + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (((@cons Z) ((cur_j + 1 )) ((@nil Z))))) = 1) ”
  &&  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 1) ”
  &&  “ (PairAtLeast rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) i j ) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full ( &( "ci" ) ) 1 ((@cons Z) ((i + 1 )) ((@nil Z))) )
  **  (IntArray.full ( &( "cj" ) ) 1 ((@cons Z) ((j + 1 )) ((@nil Z))) )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
.

Definition solver_partial_solve_wit_4 := solver_partial_solve_wit_4_pure -> solver_partial_solve_wit_4_aux.

Definition solver_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (ci_cells: (@list (@option Z))) (cj_cells: (@list (@option Z))) (retval: Z) (reps: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (reps)) = 256)) (PreH2 : (retval = 0)) (PreH3 : ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) ))) (PreH4 : (((@Zlength (@option Z)) (ci_cells)) = 1)) (PreH5 : (((@Zlength (@option Z)) (cj_cells)) = 1)) (PreH6 : (lo < hi)) (PreH7 : (Pre rows )) (PreH8 : (1 <= n)) (PreH9 : (n <= 300000)) (PreH10 : (1 <= m)) (PreH11 : (m <= 8)) (PreH12 : (n = ((@Zlength (@list Z)) (rows)))) (PreH13 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH15 : (0 <= lo)) (PreH16 : (lo <= hi)) (PreH17 : (hi <= 1000000000)) (PreH18 : (0 <= cur_i)) (PreH19 : (cur_i < n)) (PreH20 : (0 <= cur_j)) (PreH21 : (cur_j < n)) (PreH22 : (SolverSearchMeaning rows lo hi cur_i cur_j )) (PreH23 : (retval = 0)),
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (((@Zlength Z) (reps)) = 256) ”
  &&  “ (retval = 0) ”
  &&  “ ~((FeasibleAtThreshold rows (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) )) ”
  &&  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  “ (lo < hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full rep 256 reps )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
.

Definition solver_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z)  `(Inhabited (@list Z)) (PreH1 : (lo = 0)) (PreH2 : (lo >= hi)) (PreH3 : (Pre rows )) (PreH4 : (1 <= n)) (PreH5 : (n <= 300000)) (PreH6 : (1 <= m)) (PreH7 : (m <= 8)) (PreH8 : (n = ((@Zlength (@list Z)) (rows)))) (PreH9 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH11 : (0 <= lo)) (PreH12 : (lo <= hi)) (PreH13 : (hi <= 1000000000)) (PreH14 : (0 <= cur_i)) (PreH15 : (cur_i < n)) (PreH16 : (0 <= cur_j)) (PreH17 : (cur_j < n)) (PreH18 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
|--
  “ (lo = 0) ”
  &&  “ (lo >= hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  (IntArray.full bi 1 ((@cons Z) ((cur_i + 1 )) ((@nil Z))) )
  **  (IntArray.full bj 1 ((@cons Z) ((cur_j + 1 )) ((@nil Z))) )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
.

Definition solver_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (a: Z) (n: Z) (m: Z) (rep: Z) (bi: Z) (bj: Z) (cur_i: Z) (cur_j: Z) (lo: Z) (hi: Z) (bi_cells: (@list (@option Z))) (bj_cells: (@list (@option Z)))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@option Z)) (bi_cells)) = 1)) (PreH2 : (((@Zlength (@option Z)) (bj_cells)) = 1)) (PreH3 : (lo = 0)) (PreH4 : (lo >= hi)) (PreH5 : (Pre rows )) (PreH6 : (1 <= n)) (PreH7 : (n <= 300000)) (PreH8 : (1 <= m)) (PreH9 : (m <= 8)) (PreH10 : (n = ((@Zlength (@list Z)) (rows)))) (PreH11 : (m = ((@Zlength Z) ((Znth 0 rows inhabitant))))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000)))) (PreH13 : (0 <= lo)) (PreH14 : (lo <= hi)) (PreH15 : (hi <= 1000000000)) (PreH16 : (0 <= cur_i)) (PreH17 : (cur_i < n)) (PreH18 : (0 <= cur_j)) (PreH19 : (cur_j < n)) (PreH20 : (SolverSearchMeaning rows lo hi cur_i cur_j )),
  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
  **  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
|--
  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ (((@Zlength (@option Z)) (bi_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (bj_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (bi_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (bj_cells)) = 1) ”
  &&  “ (lo = 0) ”
  &&  “ (lo >= hi) ”
  &&  “ (Pre rows ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 300000) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 8) ”
  &&  “ (n = ((@Zlength (@list Z)) (rows))) ”
  &&  “ (m = ((@Zlength Z) ((Znth 0 rows inhabitant)))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (n * m ))) -> ((0 <= (Znth k ((@concat Z) (rows)) 0)) /\ ((Znth k ((@concat Z) (rows)) 0) <= 1000000000))) ”
  &&  “ (0 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 1000000000) ”
  &&  “ (0 <= cur_i) ”
  &&  “ (cur_i < n) ”
  &&  “ (0 <= cur_j) ”
  &&  “ (cur_j < n) ”
  &&  “ (SolverSearchMeaning rows lo hi cur_i cur_j ) ”
  &&  (IntArray2.full a n m rows )
  **  (IntArray.full_shape rep 256 )
  **  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
.

Definition solver_which_implies_wit_1 :=
(
forall (bi: Z) (bj: Z) ,
  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
|--
  ((bi) # Int  |->_)
  **  ((bj) # Int  |->_)
) \/
(
forall (bi: Z) (bj: Z) ,
  (IntArray.undef_full bi 1 )
  **  (IntArray.undef_full bj 1 )
|--
  EX (x: Z)  (x_2: Z) ,
  ((bj) # Int  |-> x_2)
  **  ((bi) # Int  |-> x)
).

Definition solver_which_implies_wit_2 :=
(
  ((( &( "ci" ) )) # Int  |->_)
  **  ((( &( "cj" ) )) # Int  |->_)
|--
  EX (ci_cells: (@list (@option Z)))  (cj_cells: (@list (@option Z))) ,
  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
) \/
(
  ((( &( "ci" ) )) # Int  |->_)
  **  ((( &( "cj" ) )) # Int  |->_)
|--
  EX (ci_cells: (@list (@option Z)))  (cj_cells: (@list (@option Z))) ,
  “ (((@Zlength (@option Z)) (ci_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (cj_cells)) = 1) ”
  &&  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_cells )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_cells )
).

Definition solver_which_implies_wit_3 :=
(
forall (bi: Z) (bj: Z) (ci_values: (@list Z)) (cj_values: (@list Z)) (old_is: (@list Z)) (old_js: (@list Z))  (PreH1 : (((@Zlength Z) (ci_values)) = 1)) (PreH2 : (((@Zlength Z) (cj_values)) = 1)) (PreH3 : (((@Zlength Z) (old_is)) = 1)) (PreH4 : (((@Zlength Z) (old_js)) = 1)),
  (IntArray.full ( &( "ci" ) ) 1 ci_values )
  **  (IntArray.full ( &( "cj" ) ) 1 cj_values )
  **  (IntArray.full bi 1 old_is )
  **  (IntArray.full bj 1 old_js )
|--
  ((( &( "ci" ) )) # Int  |-> (Znth 0 ci_values 0))
  **  ((( &( "cj" ) )) # Int  |-> (Znth 0 cj_values 0))
  **  ((bi) # Int  |-> (Znth 0 old_is 0))
  **  ((bj) # Int  |-> (Znth 0 old_js 0))
) \/
(
forall (bi: Z) (bj: Z) (ci_values: (@list Z)) (cj_values: (@list Z)) (old_is: (@list Z)) (old_js: (@list Z))  (PreH1 : (((@Zlength Z) (ci_values)) = 1)) (PreH2 : (((@Zlength Z) (cj_values)) = 1)) (PreH3 : (((@Zlength Z) (old_is)) = 1)) (PreH4 : (((@Zlength Z) (old_js)) = 1)),
  (IntArray.full ( &( "ci" ) ) 1 ci_values )
  **  (IntArray.full ( &( "cj" ) ) 1 cj_values )
  **  (IntArray.full bi 1 old_is )
  **  (IntArray.full bj 1 old_js )
|--
  ((( &( "ci" ) )) # Int  |-> (Znth 0 ci_values 0))
  **  ((( &( "cj" ) )) # Int  |-> (Znth 0 cj_values 0))
  **  ((bi) # Int  |-> (Znth 0 old_is 0))
  **  ((bj) # Int  |-> (Znth 0 old_js 0))
).

Definition solver_which_implies_wit_3_split_goal_spatial :=
forall (bi: Z) (bj: Z) (ci_values: (@list Z)) (cj_values: (@list Z)) (old_is: (@list Z)) (old_js: (@list Z))  (PreH1 : (((@Zlength Z) (ci_values)) = 1)) (PreH2 : (((@Zlength Z) (cj_values)) = 1)) (PreH3 : (((@Zlength Z) (old_is)) = 1)) (PreH4 : (((@Zlength Z) (old_js)) = 1)),
  (IntArray.full ( &( "ci" ) ) 1 ci_values )
  **  (IntArray.full ( &( "cj" ) ) 1 cj_values )
  **  (IntArray.full bi 1 old_is )
  **  (IntArray.full bj 1 old_js )
|--
  ((( &( "ci" ) )) # Int  |-> (Znth 0 ci_values 0))
  **  ((( &( "cj" ) )) # Int  |-> (Znth 0 cj_values 0))
  **  ((bi) # Int  |-> (Znth 0 old_is 0))
  **  ((bj) # Int  |-> (Znth 0 old_js 0))
.

Definition solver_which_implies_wit_4 :=
(
forall (ci_values: (@list (@option Z))) (cj_values: (@list (@option Z))) ,
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_values )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_values )
|--
  ((( &( "ci" ) )) # Int  |->_)
  **  ((( &( "cj" ) )) # Int  |->_)
) \/
(
forall (ci_values: (@list (@option Z))) (cj_values: (@list (@option Z))) ,
  (IntArray.mixed_full ( &( "ci" ) ) 1 ci_values )
  **  (IntArray.mixed_full ( &( "cj" ) ) 1 cj_values )
|--
  EX (x: Z)  (x_2: Z) ,
  ((( &( "cj" ) )) # Int  |-> x_2)
  **  ((( &( "ci" ) )) # Int  |-> x)
).

Definition solver_which_implies_wit_5 :=
(
forall (bi: Z) (bj: Z) (bi_values: (@list Z)) (bj_values: (@list Z)) ,
  (IntArray.full bi 1 bi_values )
  **  (IntArray.full bj 1 bj_values )
|--
  EX (bi_cells: (@list (@option Z)))  (bj_cells: (@list (@option Z))) ,
  “ (((@Zlength (@option Z)) (bi_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (bj_cells)) = 1) ”
  &&  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
) \/
(
forall (bi: Z) (bj: Z) (bi_values: (@list Z)) (bj_values: (@list Z)) ,
  (IntArray.full bi 1 bi_values )
  **  (IntArray.full bj 1 bj_values )
|--
  EX (bi_cells: (@list (@option Z)))  (bj_cells: (@list (@option Z))) ,
  “ (((@Zlength (@option Z)) (bi_cells)) = 1) ”
  &&  “ (((@Zlength (@option Z)) (bj_cells)) = 1) ”
  &&  (IntArray.mixed_full bi 1 bi_cells )
  **  (IntArray.mixed_full bj 1 bj_cells )
).

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

Axiom proof_of_feasible_safety_wit_1 : feasible_safety_wit_1.
Axiom proof_of_feasible_safety_wit_2 : feasible_safety_wit_2.
Axiom proof_of_feasible_safety_wit_3 : feasible_safety_wit_3.
Axiom proof_of_feasible_safety_wit_4 : feasible_safety_wit_4.
Axiom proof_of_feasible_safety_wit_5 : feasible_safety_wit_5.
Axiom proof_of_feasible_safety_wit_6 : feasible_safety_wit_6.
Axiom proof_of_feasible_safety_wit_7 : feasible_safety_wit_7.
Axiom proof_of_feasible_safety_wit_8 : feasible_safety_wit_8.
Axiom proof_of_feasible_safety_wit_9 : feasible_safety_wit_9.
Axiom proof_of_feasible_safety_wit_10 : feasible_safety_wit_10.
Axiom proof_of_feasible_safety_wit_11 : feasible_safety_wit_11.
Axiom proof_of_feasible_safety_wit_12 : feasible_safety_wit_12.
Axiom proof_of_feasible_safety_wit_13 : feasible_safety_wit_13.
Axiom proof_of_feasible_safety_wit_14 : feasible_safety_wit_14.
Axiom proof_of_feasible_safety_wit_15 : feasible_safety_wit_15.
Axiom proof_of_feasible_safety_wit_16 : feasible_safety_wit_16.
Axiom proof_of_feasible_safety_wit_17 : feasible_safety_wit_17.
Axiom proof_of_feasible_safety_wit_18 : feasible_safety_wit_18.
Axiom proof_of_feasible_safety_wit_19 : feasible_safety_wit_19.
Axiom proof_of_feasible_safety_wit_20 : feasible_safety_wit_20.
Axiom proof_of_feasible_safety_wit_21 : feasible_safety_wit_21.
Axiom proof_of_feasible_safety_wit_22 : feasible_safety_wit_22.
Axiom proof_of_feasible_safety_wit_23 : feasible_safety_wit_23.
Axiom proof_of_feasible_safety_wit_24 : feasible_safety_wit_24.
Axiom proof_of_feasible_safety_wit_25 : feasible_safety_wit_25.
Axiom proof_of_feasible_safety_wit_26 : feasible_safety_wit_26.
Axiom proof_of_feasible_safety_wit_27 : feasible_safety_wit_27.
Axiom proof_of_feasible_safety_wit_28 : feasible_safety_wit_28.
Axiom proof_of_feasible_safety_wit_29 : feasible_safety_wit_29.
Axiom proof_of_feasible_safety_wit_30 : feasible_safety_wit_30.
Axiom proof_of_feasible_safety_wit_31 : feasible_safety_wit_31.
Axiom proof_of_feasible_safety_wit_32 : feasible_safety_wit_32.
Axiom proof_of_feasible_safety_wit_33 : feasible_safety_wit_33.
Axiom proof_of_feasible_safety_wit_34 : feasible_safety_wit_34.
Axiom proof_of_feasible_safety_wit_35 : feasible_safety_wit_35.
Axiom proof_of_feasible_safety_wit_36 : feasible_safety_wit_36.
Axiom proof_of_feasible_safety_wit_37 : feasible_safety_wit_37.
Axiom proof_of_feasible_safety_wit_38 : feasible_safety_wit_38.
Axiom proof_of_feasible_safety_wit_39 : feasible_safety_wit_39.
Axiom proof_of_feasible_safety_wit_40 : feasible_safety_wit_40.
Axiom proof_of_feasible_safety_wit_41 : feasible_safety_wit_41.
Axiom proof_of_feasible_safety_wit_42 : feasible_safety_wit_42.
Axiom proof_of_feasible_safety_wit_43 : feasible_safety_wit_43.
Axiom proof_of_feasible_entail_wit_1 : feasible_entail_wit_1.
Axiom proof_of_feasible_entail_wit_2 : feasible_entail_wit_2.
Axiom proof_of_feasible_entail_wit_3 : feasible_entail_wit_3.
Axiom proof_of_feasible_entail_wit_4 : feasible_entail_wit_4.
Axiom proof_of_feasible_entail_wit_5_1 : feasible_entail_wit_5_1.
Axiom proof_of_feasible_entail_wit_5_2 : feasible_entail_wit_5_2.
Axiom proof_of_feasible_entail_wit_6_1 : feasible_entail_wit_6_1.
Axiom proof_of_feasible_entail_wit_6_2 : feasible_entail_wit_6_2.
Axiom proof_of_feasible_entail_wit_7 : feasible_entail_wit_7.
Axiom proof_of_feasible_entail_wit_8 : feasible_entail_wit_8.
Axiom proof_of_feasible_entail_wit_9_1 : feasible_entail_wit_9_1.
Axiom proof_of_feasible_entail_wit_9_2 : feasible_entail_wit_9_2.
Axiom proof_of_feasible_entail_wit_10_1 : feasible_entail_wit_10_1.
Axiom proof_of_feasible_entail_wit_10_2 : feasible_entail_wit_10_2.
Axiom proof_of_feasible_return_wit_1 : feasible_return_wit_1.
Axiom proof_of_feasible_return_wit_2 : feasible_return_wit_2.
Axiom proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1.
Axiom proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2.
Axiom proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3.
Axiom proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4.
Axiom proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5.
Axiom proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6.
Axiom proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7.
Axiom proof_of_feasible_partial_solve_wit_8 : feasible_partial_solve_wit_8.
Axiom proof_of_feasible_partial_solve_wit_9 : feasible_partial_solve_wit_9.
Axiom proof_of_feasible_which_implies_wit_1 : feasible_which_implies_wit_1.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4_pure : solver_partial_solve_wit_4_pure.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.
Axiom proof_of_solver_which_implies_wit_2 : solver_which_implies_wit_2.
Axiom proof_of_solver_which_implies_wit_3 : solver_which_implies_wit_3.
Axiom proof_of_solver_which_implies_wit_4 : solver_which_implies_wit_4.
Axiom proof_of_solver_which_implies_wit_5 : solver_which_implies_wit_5.

End VC_Correct.
