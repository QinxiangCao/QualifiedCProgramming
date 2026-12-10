From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.array2_ext_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P009_275A_lights_out_lib.
Local Open Scope sac.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_char_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_goal.
From SimpleC.EE.LLM_bench.Codeforces Require Import array2_ext_strategy_proof.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32.[3];  * i32.[3]], void)%ctype :=
  fun F =>
ALL (_ : Inhabited (@list Z)),
ALL (g: (@list (@list Z))),
HoareFun ([ * i32.[3];  * i32.[3]], void)%ctype
  (fun '((_ as press), (_ as out)) =>
  (“ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100)))) ”
  &&  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )))
  (fun '((_ as press), (_ as out)) (_ : unit) =>
  (EX (out_spec: (@list (@list Z))) ,
  “ (Spec g out_spec ) ”
  &&  (IntArray2.full press 3 3 g )
  **  (IntArray2.full out 3 3 out_spec )))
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
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_2 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_8 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_11 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_12 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
  **  (IntArray.full ( &( "dj" ) ) 5 ((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) )
  **  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  (IntArray2.full press 3 3 g )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH4 : (0 <= i)) (PreH5 : (i <= 3)),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_15 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH4 : (0 <= i)) (PreH5 : (i < 3)) (PreH6 : (0 <= j)) (PreH7 : (j <= 3)),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_17 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  ((( &( "tog" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_18 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  ((( &( "d" ) )) # Int  |->_)
  **  ((( &( "tog" ) )) # Int  |-> 0)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH4 : (0 <= i)) (PreH5 : (i < 3)) (PreH6 : (0 <= j)) (PreH7 : (j < 3)) (PreH8 : (0 <= d)) (PreH9 : (d <= 5)) (PreH10 : (0 <= tog)) (PreH11 : (tog <= 500)) (PreH12 : (TogglePrefix g i j d tog )),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition solver_safety_wit_20 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |->_)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((j + (Znth d lights_dj 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + (Znth d lights_dj 0) )) ”
) \/
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |->_)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((j + (Znth d lights_dj 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + (Znth d lights_dj 0) )) ”
).

Definition solver_safety_wit_20_split_goal_1 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |->_)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((j + (Znth d lights_dj 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_20_split_goal_2 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |->_)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((INT_MIN) <= (j + (Znth d lights_dj 0) )) ”
.

Definition solver_safety_wit_21 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((i + (Znth d lights_di 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth d lights_di 0) )) ”
) \/
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((i + (Znth d lights_di 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + (Znth d lights_di 0) )) ”
).

Definition solver_safety_wit_21_split_goal_1 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((i + (Znth d lights_di 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_21_split_goal_2 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |->_)
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((INT_MIN) <= (i + (Znth d lights_di 0) )) ”
.

Definition solver_safety_wit_22 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_24 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition solver_safety_wit_26 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) )) ”
) \/
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) )) ”
).

Definition solver_safety_wit_26_split_goal_1 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition solver_safety_wit_26_split_goal_2 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  ((( &( "nj" ) )) # Int  |-> (j + (Znth d lights_dj 0) ))
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "ni" ) )) # Int  |-> (i + (Znth d lights_di 0) ))
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((INT_MIN) <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) )) ”
.

Definition solver_safety_wit_27 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ))
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ))
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_34 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_35 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((d + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (d + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "d" ) )) # Int  |-> d)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_38 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_39 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d >= 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "tog" ) )) # Int  |-> tog)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_40 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (1))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (1))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  ((( &( "press" ) )) # Ptr  |-> press)
  **  ((( &( "out" ) )) # Ptr  |-> out)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
  **  (IntArray.full ( &( "dj" ) ) 5 ((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) )
  **  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  (IntArray2.full press 3 3 g )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * 0 ))) )
) \/
(
forall (g: (@list (@list Z))) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
|--
  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) = lights_dj) ”
  &&  “ (((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) = lights_di) ”
  &&  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * 0 ))) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (g: (@list (@list Z))) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
|--
  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (g: (@list (@list Z))) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
|--
  “ (((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) = lights_dj) ”
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (g: (@list (@list Z))) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
|--
  “ (((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) = lights_di) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * 0 ))) )
.

Definition solver_entail_wit_2 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 3) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + 0 ))) )
) \/
(
forall (g: (@list (@list Z))) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + 0 ))) )
).

Definition solver_entail_wit_2_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + 0 ))) )
.

Definition solver_entail_wit_3 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 5) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 500) ”
  &&  “ (TogglePrefix g i j 0 0 ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  TT && emp 
|--
  “ (TogglePrefix g i j 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  (TogglePrefix g i j 0 0 )
.

Definition solver_entail_wit_4_1 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray2.full press 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 5) ”
  &&  “ (0 <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) )) ”
  &&  “ ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= 500) ”
  &&  “ (TogglePrefix g i j (d + 1 ) (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1 ) (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) ) ”
  &&  “ ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= 500) ”
  &&  “ (0 <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) )) ”
  &&  emp
).

Definition solver_entail_wit_4_1_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (TogglePrefix g i j (d + 1 ) (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) )
.

Definition solver_entail_wit_4_1_split_goal_2 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  ((tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ) <= 500)
.

Definition solver_entail_wit_4_1_split_goal_3 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (0 <= (tog + ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)) ))
.

Definition solver_entail_wit_4_2 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  emp
).

Definition solver_entail_wit_4_2_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 0)) (PreH2 : ((i + (Znth d lights_di 0) ) < 3)) (PreH3 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH4 : (d < 5)) (PreH5 : (((@Zlength (@list Z)) (g)) = 3)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH8 : (0 <= i)) (PreH9 : (i < 3)) (PreH10 : (0 <= j)) (PreH11 : (j < 3)) (PreH12 : (0 <= d)) (PreH13 : (d <= 5)) (PreH14 : (0 <= tog)) (PreH15 : (tog <= 500)) (PreH16 : (TogglePrefix g i j d tog )),
  (TogglePrefix g i j (d + 1 ) tog )
.

Definition solver_entail_wit_4_3 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  emp
).

Definition solver_entail_wit_4_3_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) < 0)) (PreH2 : (d < 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (TogglePrefix g i j (d + 1 ) tog )
.

Definition solver_entail_wit_4_4 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  emp
).

Definition solver_entail_wit_4_4_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((i + (Znth d lights_di 0) ) >= 3)) (PreH2 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH3 : (d < 5)) (PreH4 : (((@Zlength (@list Z)) (g)) = 3)) (PreH5 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH7 : (0 <= i)) (PreH8 : (i < 3)) (PreH9 : (0 <= j)) (PreH10 : (j < 3)) (PreH11 : (0 <= d)) (PreH12 : (d <= 5)) (PreH13 : (0 <= tog)) (PreH14 : (tog <= 500)) (PreH15 : (TogglePrefix g i j d tog )),
  (TogglePrefix g i j (d + 1 ) tog )
.

Definition solver_entail_wit_4_5 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= (d + 1 )) ”
  &&  “ ((d + 1 ) <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
) \/
(
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  TT && emp 
|--
  “ (TogglePrefix g i j (d + 1 ) tog ) ”
  &&  emp
).

Definition solver_entail_wit_4_5_split_goal_1 :=
forall (g: (@list (@list Z))) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) >= 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (TogglePrefix g i j (d + 1 ) tog )
.

Definition solver_entail_wit_5 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 3) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1 ) ))) )
) \/
(
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1 ) ))) )
).

Definition solver_entail_wit_5_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j <= 3)),
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * (i + 1 ) ))) )
.

Definition solver_entail_wit_6_1 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 3) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
) \/
(
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
).

Definition solver_entail_wit_6_1_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (0))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
.

Definition solver_entail_wit_6_2 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (1))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= 3) ”
  &&  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
) \/
(
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (1))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
).

Definition solver_entail_wit_6_2_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray2.mixed_full out 3 3 (Array2.replace_mixed_row (i) (((@replace_Znth (@option Z)) (j) (((@Some Z) (1))) ((Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant)))) ((staged_output (g) (((3 * i ) + j ))))) )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + (j + 1 ) ))) )
.

Definition solver_return_wit_1 :=
(
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) ((3 * i ))) )
|--
  EX (out_spec: (@list (@list Z))) ,
  “ (Spec g out_spec ) ”
  &&  (IntArray2.full press 3 3 g )
  **  (IntArray2.full out 3 3 out_spec )
) \/
(
forall (g: (@list (@list Z))) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= 3)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i <= 3)),
  TT && emp 
|--
  EX (out_spec: (@list (@list Z))) ,
  “ ((staged_output (g) ((3 * i ))) = (Array2.some_rows (out_spec))) ”
  &&  “ (Spec g out_spec ) ”
  &&  emp
).

Definition solver_partial_solve_wit_1 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list Z)) (g)) = 3)) (PreH2 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3))) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100))))),
  (IntArray.full ( &( "dj" ) ) 5 ((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) )
  **  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.undef_full out 3 3 )
|--
  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> (((@Zlength Z) ((Znth i g inhabitant))) = 3)) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 3)) -> forall (k : Z), (((0 <= k) /\ (k < 3)) -> ((0 <= (Znth k (Znth i g inhabitant) 0)) /\ ((Znth k (Znth i g inhabitant) 0) <= 100)))) ”
  &&  (IntArray2.undef_full out 3 3 )
  **  (IntArray.full ( &( "dj" ) ) 5 ((@app Z) (((@repeat_Z Z) (0) (3))) (((@cons Z) ((-1)) (((@cons Z) (1) ((@nil Z))))))) )
  **  (IntArray.full ( &( "di" ) ) 5 ((@cons Z) (0) (((@cons Z) ((-1)) (((@cons Z) (1) (((@repeat_Z Z) (0) (2)))))))) )
  **  (IntArray2.full press 3 3 g )
.

Definition solver_partial_solve_wit_2 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (d < 5) ”
  &&  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j d tog ) ”
  &&  (((( &( "dj" ) ) + (d * sizeof(INT)))) # Int  |-> (Znth d lights_dj 0))
  **  (IntArray.missing_i ( &( "dj" ) ) d 0 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
.

Definition solver_partial_solve_wit_3 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : (d < 5)) (PreH2 : (((@Zlength (@list Z)) (g)) = 3)) (PreH3 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH5 : (0 <= i)) (PreH6 : (i < 3)) (PreH7 : (0 <= j)) (PreH8 : (j < 3)) (PreH9 : (0 <= d)) (PreH10 : (d <= 5)) (PreH11 : (0 <= tog)) (PreH12 : (tog <= 500)) (PreH13 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ (d < 5) ”
  &&  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j d tog ) ”
  &&  (((( &( "di" ) ) + (d * sizeof(INT)))) # Int  |-> (Znth d lights_di 0))
  **  (IntArray.missing_i ( &( "di" ) ) d 0 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
.

Definition solver_partial_solve_wit_4 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) (PreH1 : ((j + (Znth d lights_dj 0) ) < 3)) (PreH2 : ((j + (Znth d lights_dj 0) ) >= 0)) (PreH3 : ((i + (Znth d lights_di 0) ) < 3)) (PreH4 : ((i + (Znth d lights_di 0) ) >= 0)) (PreH5 : (d < 5)) (PreH6 : (((@Zlength (@list Z)) (g)) = 3)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < 3)) (PreH11 : (0 <= j)) (PreH12 : (j < 3)) (PreH13 : (0 <= d)) (PreH14 : (d <= 5)) (PreH15 : (0 <= tog)) (PreH16 : (tog <= 500)) (PreH17 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((j + (Znth d lights_dj 0) ) < 3) ”
  &&  “ ((j + (Znth d lights_dj 0) ) >= 0) ”
  &&  “ ((i + (Znth d lights_di 0) ) < 3) ”
  &&  “ ((i + (Znth d lights_di 0) ) >= 0) ”
  &&  “ (d < 5) ”
  &&  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j d tog ) ”
  &&  ((((press + ((i + (Znth d lights_di 0) ) * (3 * sizeof(INT)))) + ((j + (Znth d lights_dj 0) ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((j + (Znth d lights_dj 0) )) ((Znth (i + (Znth d lights_di 0) ) g inhabitant)) (0)))
  **  (IntArray.missing_i (press + ((i + (Znth d lights_di 0) ) * (3 * sizeof(INT)))) (j + (Znth d lights_dj 0) ) 0 3 (Znth (i + (Znth d lights_di 0) ) g inhabitant) )
  **  (IntArray2.missing_i press (i + (Znth d lights_di 0) ) 0 3 3 g )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
.

Definition solver_partial_solve_wit_5 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) <> 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog % ( 2 ) ) <> 0) ”
  &&  “ (d >= 5) ”
  &&  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j d tog ) ”
  &&  ((((out + (i * (3 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (out + (i * (3 * sizeof(INT)))) j 0 3 (Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant) )
  **  (IntArray2.mixed_missing_i out i 0 3 3 (staged_output (g) (((3 * i ) + j ))) )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
.

Definition solver_partial_solve_wit_6 :=
forall (g: (@list (@list Z))) (press: Z) (out: Z) (i: Z) (j: Z) (d: Z) (tog: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@option Z))) (PreH1 : ((tog % ( 2 ) ) = 0)) (PreH2 : (d >= 5)) (PreH3 : (((@Zlength (@list Z)) (g)) = 3)) (PreH4 : forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100)))) (PreH6 : (0 <= i)) (PreH7 : (i < 3)) (PreH8 : (0 <= j)) (PreH9 : (j < 3)) (PreH10 : (0 <= d)) (PreH11 : (d <= 5)) (PreH12 : (0 <= tog)) (PreH13 : (tog <= 500)) (PreH14 : (TogglePrefix g i j d tog )),
  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
  **  (IntArray2.mixed_full out 3 3 (staged_output (g) (((3 * i ) + j ))) )
|--
  “ ((tog % ( 2 ) ) = 0) ”
  &&  “ (d >= 5) ”
  &&  “ (((@Zlength (@list Z)) (g)) = 3) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < 3)) -> (((@Zlength Z) ((Znth r g inhabitant))) = 3)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 3)) /\ (0 <= c)) /\ (c < 3)) -> ((0 <= (Znth c (Znth r g inhabitant) 0)) /\ ((Znth c (Znth r g inhabitant) 0) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 3) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 3) ”
  &&  “ (0 <= d) ”
  &&  “ (d <= 5) ”
  &&  “ (0 <= tog) ”
  &&  “ (tog <= 500) ”
  &&  “ (TogglePrefix g i j d tog ) ”
  &&  ((((out + (i * (3 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.mixed_missing_i (out + (i * (3 * sizeof(INT)))) j 0 3 (Znth i (staged_output (g) (((3 * i ) + j ))) inhabitant) )
  **  (IntArray2.mixed_missing_i out i 0 3 3 (staged_output (g) (((3 * i ) + j ))) )
  **  (IntArray.full ( &( "di" ) ) 5 lights_di )
  **  (IntArray.full ( &( "dj" ) ) 5 lights_dj )
  **  (IntArray2.full press 3 3 g )
.

Definition solver_which_implies_wit_1 :=
(
forall (g: (@list (@list Z))) (out: Z) ,
  (IntArray2.undef_full out 3 3 )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
) \/
(
forall (g: (@list (@list Z))) (out: Z) ,
  (IntArray2.undef_full out 3 3 )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
).

Definition solver_which_implies_wit_1_split_goal_spatial :=
forall (g: (@list (@list Z))) (out: Z) ,
  (IntArray2.undef_full out 3 3 )
|--
  (IntArray2.mixed_full out 3 3 (staged_output (g) (0)) )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.
Include array2_char_Strategy_Correct.
Include array2_ext_Strategy_Correct.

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
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Axiom proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Axiom proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Axiom proof_of_solver_entail_wit_4_4 : solver_entail_wit_4_4.
Axiom proof_of_solver_entail_wit_4_5 : solver_entail_wit_4_5.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_which_implies_wit_1 : solver_which_implies_wit_1.

End VC_Correct.
