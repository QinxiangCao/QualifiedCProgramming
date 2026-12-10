From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P044_837C_two_seals_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (_ : Inhabited (Z * Z)),
ALL (paper: (Z * Z)),
ALL (seals: (@list (Z * Z))),
HoareFun ([ * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as a), (_ as b))))) =>
  (EX (xs_spec: (@list Z))  (ys_spec: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100))) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant)))))) ”
  &&  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )))
  (fun '((_ as x), ((_ as y), ((_ as n), ((_ as a), (_ as b))))) retval =>
  (EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (Spec paper seals retval ) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec_2 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec_2 0) = ((@snd Z Z) ((Znth i seals inhabitant)))))) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )))
  F.
End solver.
Module fits.
Definition default : naive_C_Rules.Spec ([i32; i32; i32; i32; i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32; i32; i32; i32; i32], i32)%ctype
  (fun '((_ as w1), ((_ as h1), ((_ as w2), ((_ as h2), ((_ as a), (_ as b)))))) =>
  (“ (1 <= w1) ”
  &&  “ (w1 <= 100) ”
  &&  “ (1 <= h1) ”
  &&  “ (h1 <= 100) ”
  &&  “ (1 <= w2) ”
  &&  “ (w2 <= 100) ”
  &&  “ (1 <= h2) ”
  &&  “ (h2 <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  emp))
  (fun '((_ as w1), ((_ as h1), ((_ as w2), ((_ as h2), ((_ as a), (_ as b)))))) retval =>
(orp
  (“ (retval = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp)
  (“ (retval = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp)))
  F.
End fits.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module fits.
Definition default : Assertion :=
  func_ptr_spec ( &( "fits" ) ) Specs.fits.default.
End fits.
End FnPtrSpec.

(*----- Function fits -----*)

Definition fits_safety_wit_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (1 <= w1)) (PreH2 : (w1 <= 100)) (PreH3 : (1 <= h1)) (PreH4 : (h1 <= 100)) (PreH5 : (1 <= w2)) (PreH6 : (w2 <= 100)) (PreH7 : (1 <= h2)) (PreH8 : (h2 <= 100)) (PreH9 : (1 <= a)) (PreH10 : (a <= 100)) (PreH11 : (1 <= b)) (PreH12 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((w1 + w2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (w1 + w2 )) ”
.

Definition fits_safety_wit_2 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fits_safety_wit_3 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fits_safety_wit_4 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h1 > b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((h1 + h2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h1 + h2 )) ”
.

Definition fits_safety_wit_5 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h2 > b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((h1 + h2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h1 + h2 )) ”
.

Definition fits_safety_wit_6 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((w1 + w2 ) > a)) (PreH2 : (1 <= w1)) (PreH3 : (w1 <= 100)) (PreH4 : (1 <= h1)) (PreH5 : (h1 <= 100)) (PreH6 : (1 <= w2)) (PreH7 : (w2 <= 100)) (PreH8 : (1 <= h2)) (PreH9 : (h2 <= 100)) (PreH10 : (1 <= a)) (PreH11 : (a <= 100)) (PreH12 : (1 <= b)) (PreH13 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ ((h1 + h2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (h1 + h2 )) ”
.

Definition fits_safety_wit_7 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) <= b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ False ”
.

Definition fits_safety_wit_8 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) <= b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ False ”
.

Definition fits_safety_wit_9 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fits_safety_wit_10 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition fits_safety_wit_11 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fits_safety_wit_12 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fits_safety_wit_13 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : ((w1 + w2 ) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fits_safety_wit_14 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fits_safety_wit_15 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ((( &( "w1" ) )) # Int  |-> w1)
  **  ((( &( "h1" ) )) # Int  |-> h1)
  **  ((( &( "w2" ) )) # Int  |-> w2)
  **  ((( &( "h2" ) )) # Int  |-> h2)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition fits_return_wit_1 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
).

Definition fits_return_wit_1_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h1 > b)) (PreH3 : (h1 > h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ~((FitsDims w1 h1 w2 h2 a b ))
.

Definition fits_return_wit_2 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
).

Definition fits_return_wit_2_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : (h2 > b)) (PreH3 : (h1 <= h2)) (PreH4 : ((w1 + w2 ) <= a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ~((FitsDims w1 h1 w2 h2 a b ))
.

Definition fits_return_wit_3 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : ((w1 + w2 ) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : ((w1 + w2 ) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)),
  TT && emp 
|--
  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
).

Definition fits_return_wit_3_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : ((h1 + h2 ) > b)) (PreH2 : ((w1 + w2 ) > a)) (PreH3 : (1 <= w1)) (PreH4 : (w1 <= 100)) (PreH5 : (1 <= h1)) (PreH6 : (h1 <= 100)) (PreH7 : (1 <= w2)) (PreH8 : (w2 <= 100)) (PreH9 : (1 <= h2)) (PreH10 : (h2 <= 100)) (PreH11 : (1 <= a)) (PreH12 : (a <= 100)) (PreH13 : (1 <= b)) (PreH14 : (b <= 100)),
  ~((FitsDims w1 h1 w2 h2 a b ))
.

Definition fits_return_wit_4 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
).

Definition fits_return_wit_4_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 > a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ~((FitsDims w1 h1 w2 h2 a b ))
.

Definition fits_return_wit_5 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (0 = 0) ”
  &&  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ ~((FitsDims w1 h1 w2 h2 a b )) ”
  &&  emp
).

Definition fits_return_wit_5_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 > a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  ~((FitsDims w1 h1 w2 h2 a b ))
.

Definition fits_return_wit_6 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
).

Definition fits_return_wit_6_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w2 <= a)) (PreH2 : (w1 <= w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  (FitsDims w1 h1 w2 h2 a b )
.

Definition fits_return_wit_7 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
).

Definition fits_return_wit_7_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (w1 <= a)) (PreH2 : (w1 > w2)) (PreH3 : ((h1 + h2 ) <= b)) (PreH4 : ((w1 + w2 ) > a)) (PreH5 : (1 <= w1)) (PreH6 : (w1 <= 100)) (PreH7 : (1 <= h1)) (PreH8 : (h1 <= 100)) (PreH9 : (1 <= w2)) (PreH10 : (w2 <= 100)) (PreH11 : (1 <= h2)) (PreH12 : (h2 <= 100)) (PreH13 : (1 <= a)) (PreH14 : (a <= 100)) (PreH15 : (1 <= b)) (PreH16 : (b <= 100)),
  (FitsDims w1 h1 w2 h2 a b )
.

Definition fits_return_wit_8 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
).

Definition fits_return_wit_8_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h2 <= b)) (PreH2 : (h1 <= h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  (FitsDims w1 h1 w2 h2 a b )
.

Definition fits_return_wit_9 :=
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  TT && emp 
|--
  “ (1 = 1) ”
  &&  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
) \/
(
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  TT && emp 
|--
  “ (FitsDims w1 h1 w2 h2 a b ) ”
  &&  emp
).

Definition fits_return_wit_9_split_goal_1 :=
forall (w1: Z) (h1: Z) (w2: Z) (h2: Z) (a: Z) (b: Z)  (PreH1 : (h1 <= b)) (PreH2 : (h1 > h2)) (PreH3 : ((w1 + w2 ) <= a)) (PreH4 : (1 <= w1)) (PreH5 : (w1 <= 100)) (PreH6 : (1 <= h1)) (PreH7 : (h1 <= 100)) (PreH8 : (1 <= w2)) (PreH9 : (w2 <= 100)) (PreH10 : (1 <= h2)) (PreH11 : (h2 <= 100)) (PreH12 : (1 <= a)) (PreH13 : (a <= 100)) (PreH14 : (1 <= b)) (PreH15 : (b <= 100)),
  (FitsDims w1 h1 w2 h2 a b )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_4 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  ((( &( "ri" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@fst Z Z) (paper)) = a)) (PreH8 : (((@snd Z Z) (paper)) = b)) (PreH9 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH10 : (((@Zlength Z) (xs_spec)) = n)) (PreH11 : (((@Zlength Z) (ys_spec)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH13 : (0 <= i)) (PreH14 : (i < j)) (PreH15 : (j < n)) (PreH16 : (0 <= ri)) (PreH17 : (ri <= 2)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j ri 0 best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_7 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri < 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  ((( &( "rj" ) )) # Int  |->_)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@fst Z Z) (paper)) = a)) (PreH8 : (((@snd Z Z) (paper)) = b)) (PreH9 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH10 : (((@Zlength Z) (xs_spec)) = n)) (PreH11 : (((@Zlength Z) (ys_spec)) = n)) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH13 : (0 <= i)) (PreH14 : (i < j)) (PreH15 : (j < n)) (PreH16 : (0 <= ri)) (PreH17 : (ri < 2)) (PreH18 : (0 <= rj)) (PreH19 : (rj <= 2)) (PreH20 : (0 <= best)) (PreH21 : (best <= 20000)) (PreH22 : (BestBefore paper seals i j ri rj best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_9 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri = 0)) (PreH2 : (ri <> 0)) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@fst Z Z) (paper)))) (PreH5 : (((@fst Z Z) (paper)) <= 100)) (PreH6 : (1 <= ((@snd Z Z) (paper)))) (PreH7 : (((@snd Z Z) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@fst Z Z) (paper)) = a)) (PreH11 : (((@snd Z Z) (paper)) = b)) (PreH12 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH13 : (((@Zlength Z) (xs_spec)) = n)) (PreH14 : (((@Zlength Z) (ys_spec)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH16 : (0 <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : (0 <= ri)) (PreH20 : (ri < 2)) (PreH21 : (0 <= rj)) (PreH22 : (rj <= 2)) (PreH23 : (0 <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h1" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
|--
  “ False ”
.

Definition solver_safety_wit_10 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri <> 0)) (PreH2 : (ri = 0)) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@fst Z Z) (paper)))) (PreH5 : (((@fst Z Z) (paper)) <= 100)) (PreH6 : (1 <= ((@snd Z Z) (paper)))) (PreH7 : (((@snd Z Z) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@fst Z Z) (paper)) = a)) (PreH11 : (((@snd Z Z) (paper)) = b)) (PreH12 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH13 : (((@Zlength Z) (xs_spec)) = n)) (PreH14 : (((@Zlength Z) (ys_spec)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH16 : (0 <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : (0 <= ri)) (PreH20 : (ri < 2)) (PreH21 : (0 <= rj)) (PreH22 : (rj <= 2)) (PreH23 : (0 <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h1" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full y n ys_spec )
|--
  “ False ”
.

Definition solver_safety_wit_11 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h2" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_12 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj = 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h2" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_13 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h2" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_14 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj = 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  ((( &( "h2" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_15 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_16 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_17 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_18 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_19 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_20 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_21 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_22 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ False ”
.

Definition solver_safety_wit_23 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
).

Definition solver_safety_wit_23_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_23_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
.

Definition solver_safety_wit_24 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
).

Definition solver_safety_wit_24_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_24_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
.

Definition solver_safety_wit_25 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
.

Definition solver_safety_wit_26 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
).

Definition solver_safety_wit_26_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_26_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
.

Definition solver_safety_wit_27 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
).

Definition solver_safety_wit_27_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_27_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
.

Definition solver_safety_wit_28 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
).

Definition solver_safety_wit_28_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_28_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth i ys_spec 0) * (Znth i xs_spec 0) )) ”
.

Definition solver_safety_wit_29 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
).

Definition solver_safety_wit_29_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_29_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
.

Definition solver_safety_wit_30 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
).

Definition solver_safety_wit_30_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j ys_spec 0) * (Znth j xs_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_30_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth j ys_spec 0) * (Znth j xs_spec 0) )) ”
.

Definition solver_safety_wit_31 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
).

Definition solver_safety_wit_31_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_31_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
.

Definition solver_safety_wit_32 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
).

Definition solver_safety_wit_32_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= INT_MAX) ”
.

Definition solver_safety_wit_32_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
.

Definition solver_safety_wit_33 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
).

Definition solver_safety_wit_33_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth j xs_spec 0) * (Znth j ys_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_33_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth j xs_spec 0) * (Znth j ys_spec 0) )) ”
.

Definition solver_safety_wit_34 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
).

Definition solver_safety_wit_34_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) <= INT_MAX) ”
.

Definition solver_safety_wit_34_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  ((( &( "area" ) )) # Int  |->_)
  **  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((Znth i xs_spec 0) * (Znth i ys_spec 0) )) ”
.

Definition solver_safety_wit_35 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_36 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_37 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition solver_safety_wit_38 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_39 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri < 2)) (PreH19 : (0 <= rj)) (PreH20 : (rj <= 2)) (PreH21 : (0 <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ ((ri + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (ri + 1 )) ”
.

Definition solver_safety_wit_40 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri < 2)) (PreH19 : (0 <= rj)) (PreH20 : (rj <= 2)) (PreH21 : (0 <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best )),
  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_41 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ))
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_42 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_43 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ))
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_44 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_45 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ))
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_46 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_47 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ))
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_48 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_49 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_50 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_51 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_52 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_53 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_54 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_55 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_56 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_57 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_58 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_59 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_60 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_61 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_62 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_63 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((rj + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rj + 1 )) ”
.

Definition solver_safety_wit_64 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "a" ) )) # Int  |-> a)
  **  ((( &( "b" ) )) # Int  |-> b)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "ri" ) )) # Int  |-> ri)
  **  ((( &( "rj" ) )) # Int  |-> rj)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 20000) ”
  &&  “ (BestBefore paper seals 0 (0 + 1 ) 0 0 0 ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  TT && emp 
|--
  “ (BestBefore paper seals 0 (0 + 1 ) 0 0 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  (BestBefore paper seals 0 (0 + 1 ) 0 0 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z))  `(Inhabited (Z * Z)) (PreH1 : (1 <= ((@fst Z Z) (paper)))) (PreH2 : (((@fst Z Z) (paper)) <= 100)) (PreH3 : (1 <= ((@snd Z Z) (paper)))) (PreH4 : (((@snd Z Z) (paper)) <= 100)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((((1 <= ((@fst Z Z) ((Znth i seals inhabitant)))) /\ (((@fst Z Z) ((Znth i seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth i seals inhabitant))))) /\ (((@snd Z Z) ((Znth i seals inhabitant))) <= 100)))) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < n)) -> (((Znth i xs_spec 0) = ((@fst Z Z) ((Znth i seals inhabitant)))) /\ ((Znth i ys_spec 0) = ((@snd Z Z) ((Znth i seals inhabitant))))))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))
.

Definition solver_entail_wit_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i < n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i (i + 1 ) 0 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
.

Definition solver_entail_wit_3 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j < n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j 0 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
.

Definition solver_entail_wit_4 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri < 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
.

Definition solver_entail_wit_5_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  “ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
.

Definition solver_entail_wit_5_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  (“ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_5_3 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  “ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
.

Definition solver_entail_wit_5_4 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (“ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_5_5 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  “ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
.

Definition solver_entail_wit_5_6 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (“ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_5_7 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  “ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
.

Definition solver_entail_wit_5_8 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 0) ”
  &&  “ ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 = 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (“ (retval = 0) ”
  &&  “ ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval = 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_6_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  (“ (retval = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_6_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  “ (retval = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
.

Definition solver_entail_wit_6_3 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (“ (retval = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_6_4 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
|--
  “ (retval = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0))
.

Definition solver_entail_wit_6_5 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (“ (retval = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_6_6 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  “ (retval = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
.

Definition solver_entail_wit_6_7 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  (EX (retval_2: Z) ,
  “ (retval_2 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_2 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_3: Z) ,
  “ (retval_3 = 1) ”
  &&  “ (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_3 <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i xs_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i ys_spec 0)))
  ||
  (EX (retval_4: Z) ,
  “ (retval_4 = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval_4 <> 0) ”
  &&  (IntArray.full x n xs_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.full y n ys_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
  ||
  (“ (retval = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0)))
.

Definition solver_entail_wit_6_8 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 1)) (PreH2 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
|--
  “ (retval = 1) ”
  &&  “ (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full y n ys_spec )
  **  ((( &( "h2" ) )) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.full x n xs_spec )
  **  ((( &( "w2" ) )) # Int  |-> (Znth j xs_spec 0))
  **  ((( &( "h1" ) )) # Int  |-> (Znth i ys_spec 0))
  **  ((( &( "w1" ) )) # Int  |-> (Znth i xs_spec 0))
.

Definition solver_entail_wit_7 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals (i + 1 ) ((i + 1 ) + 1 ) 0 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  TT && emp 
|--
  “ (BestBefore paper seals (i + 1 ) ((i + 1 ) + 1 ) 0 0 best ) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (j >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < n)) (PreH16 : ((i + 1 ) <= j)) (PreH17 : (j <= n)) (PreH18 : (0 <= best)) (PreH19 : (best <= 20000)) (PreH20 : (BestBefore paper seals i j 0 0 best )),
  (BestBefore paper seals (i + 1 ) ((i + 1 ) + 1 ) 0 0 best )
.

Definition solver_entail_wit_8 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((i + 1 ) <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i (j + 1 ) 0 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  TT && emp 
|--
  “ (BestBefore paper seals i (j + 1 ) 0 0 best ) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri <= 2)) (PreH19 : (0 <= best)) (PreH20 : (best <= 20000)) (PreH21 : (BestBefore paper seals i j ri 0 best )),
  (BestBefore paper seals i (j + 1 ) 0 0 best )
.

Definition solver_entail_wit_9 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri < 2)) (PreH19 : (0 <= rj)) (PreH20 : (rj <= 2)) (PreH21 : (0 <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= (ri + 1 )) ”
  &&  “ ((ri + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j (ri + 1 ) 0 best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri < 2)) (PreH19 : (0 <= rj)) (PreH20 : (rj <= 2)) (PreH21 : (0 <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best )),
  TT && emp 
|--
  “ (BestBefore paper seals i j (ri + 1 ) 0 best ) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj >= 2)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i < j)) (PreH16 : (j < n)) (PreH17 : (0 <= ri)) (PreH18 : (ri < 2)) (PreH19 : (0 <= rj)) (PreH20 : (rj <= 2)) (PreH21 : (0 <= best)) (PreH22 : (best <= 20000)) (PreH23 : (BestBefore paper seals i j ri rj best )),
  (BestBefore paper seals i j (ri + 1 ) 0 best )
.

Definition solver_entail_wit_10_1 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
  &&  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) ) ”
  &&  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000) ”
  &&  emp
).

Definition solver_entail_wit_10_1_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j ri (rj + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) )
.

Definition solver_entail_wit_10_1_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000)
.

Definition solver_entail_wit_10_2 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
  &&  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (0 + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) ) ”
  &&  “ ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000) ”
  &&  emp
).

Definition solver_entail_wit_10_2_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j ri (0 + 1 ) (((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) )
.

Definition solver_entail_wit_10_2_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000)
.

Definition solver_entail_wit_10_3 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) )) ”
  &&  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (rj + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) ) ”
  &&  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000) ”
  &&  emp
).

Definition solver_entail_wit_10_3_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j 0 (rj + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) )
.

Definition solver_entail_wit_10_3_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= 20000)
.

Definition solver_entail_wit_10_4 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) )) ”
  &&  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (0 + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) ) ”
  &&  “ ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000) ”
  &&  emp
).

Definition solver_entail_wit_10_4_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j 0 (0 + 1 ) (((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) )
.

Definition solver_entail_wit_10_4_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) > best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= 20000)
.

Definition solver_entail_wit_10_5 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_5_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j ri (rj + 1 ) best )
.

Definition solver_entail_wit_10_6 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (0 + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_6_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i ys_spec 0) * (Znth i xs_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri <> 0)) (PreH7 : (ri <> 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j ri (0 + 1 ) best )
.

Definition solver_entail_wit_10_7 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (rj + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_7_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j ys_spec 0) * (Znth j xs_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b )) (PreH4 : (rj <> 0)) (PreH5 : (rj <> 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j 0 (rj + 1 ) best )
.

Definition solver_entail_wit_10_8 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (0 + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_8_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : ((((Znth i xs_spec 0) * (Znth i ys_spec 0) ) + ((Znth j xs_spec 0) * (Znth j ys_spec 0) ) ) <= best)) (PreH2 : (retval = 1)) (PreH3 : (FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b )) (PreH4 : (rj = 0)) (PreH5 : (rj = 0)) (PreH6 : (ri = 0)) (PreH7 : (ri = 0)) (PreH8 : (rj < 2)) (PreH9 : (1 <= ((@fst Z Z) (paper)))) (PreH10 : (((@fst Z Z) (paper)) <= 100)) (PreH11 : (1 <= ((@snd Z Z) (paper)))) (PreH12 : (((@snd Z Z) (paper)) <= 100)) (PreH13 : (1 <= n)) (PreH14 : (n <= 100)) (PreH15 : (((@fst Z Z) (paper)) = a)) (PreH16 : (((@snd Z Z) (paper)) = b)) (PreH17 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH18 : (((@Zlength Z) (xs_spec)) = n)) (PreH19 : (((@Zlength Z) (ys_spec)) = n)) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH21 : (0 <= i)) (PreH22 : (i < j)) (PreH23 : (j < n)) (PreH24 : (0 <= ri)) (PreH25 : (ri < 2)) (PreH26 : (0 <= rj)) (PreH27 : (rj <= 2)) (PreH28 : (0 <= best)) (PreH29 : (best <= 20000)) (PreH30 : (BestBefore paper seals i j ri rj best )) (PreH31 : (retval <> 0)),
  (BestBefore paper seals i j 0 (0 + 1 ) best )
.

Definition solver_entail_wit_10_9 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_9_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (BestBefore paper seals i j ri (rj + 1 ) best )
.

Definition solver_entail_wit_10_10 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j ri (0 + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_10_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i ys_spec 0) (Znth i xs_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri <> 0)) (PreH6 : (ri <> 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (BestBefore paper seals i j ri (0 + 1 ) best )
.

Definition solver_entail_wit_10_11 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (rj + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_11_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j ys_spec 0) (Znth j xs_spec 0) a b ))) (PreH3 : (rj <> 0)) (PreH4 : (rj <> 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (BestBefore paper seals i j 0 (rj + 1 ) best )
.

Definition solver_entail_wit_10_12 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec_2 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec_2 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= (rj + 1 )) ”
  &&  “ ((rj + 1 ) <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri (rj + 1 ) best ) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  TT && emp 
|--
  “ (BestBefore paper seals i j 0 (0 + 1 ) best ) ”
  &&  emp
).

Definition solver_entail_wit_10_12_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z) (retval: Z)  `(Inhabited (Z * Z)) (PreH1 : (retval = 0)) (PreH2 : ~((FitsDims (Znth i xs_spec 0) (Znth i ys_spec 0) (Znth j xs_spec 0) (Znth j ys_spec 0) a b ))) (PreH3 : (rj = 0)) (PreH4 : (rj = 0)) (PreH5 : (ri = 0)) (PreH6 : (ri = 0)) (PreH7 : (rj < 2)) (PreH8 : (1 <= ((@fst Z Z) (paper)))) (PreH9 : (((@fst Z Z) (paper)) <= 100)) (PreH10 : (1 <= ((@snd Z Z) (paper)))) (PreH11 : (((@snd Z Z) (paper)) <= 100)) (PreH12 : (1 <= n)) (PreH13 : (n <= 100)) (PreH14 : (((@fst Z Z) (paper)) = a)) (PreH15 : (((@snd Z Z) (paper)) = b)) (PreH16 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH17 : (((@Zlength Z) (xs_spec)) = n)) (PreH18 : (((@Zlength Z) (ys_spec)) = n)) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH20 : (0 <= i)) (PreH21 : (i < j)) (PreH22 : (j < n)) (PreH23 : (0 <= ri)) (PreH24 : (ri < 2)) (PreH25 : (0 <= rj)) (PreH26 : (rj <= 2)) (PreH27 : (0 <= best)) (PreH28 : (best <= 20000)) (PreH29 : (BestBefore paper seals i j ri rj best )) (PreH30 : (retval = 0)),
  (BestBefore paper seals i j 0 (0 + 1 ) best )
.

Definition solver_return_wit_1 :=
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  EX (xs_spec_2: (@list Z))  (ys_spec_2: (@list Z)) ,
  “ (Spec paper seals best ) ”
  &&  “ (((@Zlength Z) (xs_spec_2)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec_2)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> (((Znth i_2 xs_spec_2 0) = ((@fst Z Z) ((Znth i_2 seals inhabitant)))) /\ ((Znth i_2 ys_spec_2 0) = ((@snd Z Z) ((Znth i_2 seals inhabitant)))))) ”
  &&  (IntArray.full x n xs_spec_2 )
  **  (IntArray.full y n ys_spec_2 )
) \/
(
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  TT && emp 
|--
  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> (((Znth i_2 xs_spec 0) = ((@fst Z Z) ((Znth i_2 seals inhabitant)))) /\ ((Znth i_2 ys_spec 0) = ((@snd Z Z) ((Znth i_2 seals inhabitant)))))) ”
  &&  “ (Spec paper seals best ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> (((Znth i_2 xs_spec 0) = ((@fst Z Z) ((Znth i_2 seals inhabitant)))) /\ ((Znth i_2 ys_spec 0) = ((@snd Z Z) ((Znth i_2 seals inhabitant))))))
.

Definition solver_return_wit_1_split_goal_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (i >= n)) (PreH2 : (1 <= ((@fst Z Z) (paper)))) (PreH3 : (((@fst Z Z) (paper)) <= 100)) (PreH4 : (1 <= ((@snd Z Z) (paper)))) (PreH5 : (((@snd Z Z) (paper)) <= 100)) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@fst Z Z) (paper)) = a)) (PreH9 : (((@snd Z Z) (paper)) = b)) (PreH10 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH11 : (((@Zlength Z) (xs_spec)) = n)) (PreH12 : (((@Zlength Z) (ys_spec)) = n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= best)) (PreH17 : (best <= 20000)) (PreH18 : (BestBefore paper seals i (i + 1 ) 0 0 best )),
  (Spec paper seals best )
.

Definition solver_partial_solve_wit_1 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri <> 0)) (PreH2 : (ri <> 0)) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@fst Z Z) (paper)))) (PreH5 : (((@fst Z Z) (paper)) <= 100)) (PreH6 : (1 <= ((@snd Z Z) (paper)))) (PreH7 : (((@snd Z Z) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@fst Z Z) (paper)) = a)) (PreH11 : (((@snd Z Z) (paper)) = b)) (PreH12 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH13 : (((@Zlength Z) (xs_spec)) = n)) (PreH14 : (((@Zlength Z) (ys_spec)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH16 : (0 <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : (0 <= ri)) (PreH20 : (ri < 2)) (PreH21 : (0 <= rj)) (PreH22 : (rj <= 2)) (PreH23 : (0 <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (i * sizeof(INT)))) # Int  |-> (Znth i xs_spec 0))
  **  (IntArray.missing_i x i 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_2 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri = 0)) (PreH2 : (ri = 0)) (PreH3 : (rj < 2)) (PreH4 : (1 <= ((@fst Z Z) (paper)))) (PreH5 : (((@fst Z Z) (paper)) <= 100)) (PreH6 : (1 <= ((@snd Z Z) (paper)))) (PreH7 : (((@snd Z Z) (paper)) <= 100)) (PreH8 : (1 <= n)) (PreH9 : (n <= 100)) (PreH10 : (((@fst Z Z) (paper)) = a)) (PreH11 : (((@snd Z Z) (paper)) = b)) (PreH12 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH13 : (((@Zlength Z) (xs_spec)) = n)) (PreH14 : (((@Zlength Z) (ys_spec)) = n)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH16 : (0 <= i)) (PreH17 : (i < j)) (PreH18 : (j < n)) (PreH19 : (0 <= ri)) (PreH20 : (ri < 2)) (PreH21 : (0 <= rj)) (PreH22 : (rj <= 2)) (PreH23 : (0 <= best)) (PreH24 : (best <= 20000)) (PreH25 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (i * sizeof(INT)))) # Int  |-> (Znth i ys_spec 0))
  **  (IntArray.missing_i y i 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_3 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri <> 0)) (PreH2 : (rj < 2)) (PreH3 : (1 <= ((@fst Z Z) (paper)))) (PreH4 : (((@fst Z Z) (paper)) <= 100)) (PreH5 : (1 <= ((@snd Z Z) (paper)))) (PreH6 : (((@snd Z Z) (paper)) <= 100)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (((@fst Z Z) (paper)) = a)) (PreH10 : (((@snd Z Z) (paper)) = b)) (PreH11 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH12 : (((@Zlength Z) (xs_spec)) = n)) (PreH13 : (((@Zlength Z) (ys_spec)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH15 : (0 <= i)) (PreH16 : (i < j)) (PreH17 : (j < n)) (PreH18 : (0 <= ri)) (PreH19 : (ri < 2)) (PreH20 : (0 <= rj)) (PreH21 : (rj <= 2)) (PreH22 : (0 <= best)) (PreH23 : (best <= 20000)) (PreH24 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (i * sizeof(INT)))) # Int  |-> (Znth i ys_spec 0))
  **  (IntArray.missing_i y i 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_4 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (ri = 0)) (PreH2 : (rj < 2)) (PreH3 : (1 <= ((@fst Z Z) (paper)))) (PreH4 : (((@fst Z Z) (paper)) <= 100)) (PreH5 : (1 <= ((@snd Z Z) (paper)))) (PreH6 : (((@snd Z Z) (paper)) <= 100)) (PreH7 : (1 <= n)) (PreH8 : (n <= 100)) (PreH9 : (((@fst Z Z) (paper)) = a)) (PreH10 : (((@snd Z Z) (paper)) = b)) (PreH11 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH12 : (((@Zlength Z) (xs_spec)) = n)) (PreH13 : (((@Zlength Z) (ys_spec)) = n)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH15 : (0 <= i)) (PreH16 : (i < j)) (PreH17 : (j < n)) (PreH18 : (0 <= ri)) (PreH19 : (ri < 2)) (PreH20 : (0 <= rj)) (PreH21 : (rj <= 2)) (PreH22 : (0 <= best)) (PreH23 : (best <= 20000)) (PreH24 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (i * sizeof(INT)))) # Int  |-> (Znth i xs_spec 0))
  **  (IntArray.missing_i x i 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_5 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (j * sizeof(INT)))) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.missing_i x j 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_6 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj = 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (j * sizeof(INT)))) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.missing_i y j 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_7 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (j * sizeof(INT)))) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.missing_i x j 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_8 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj = 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (j * sizeof(INT)))) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.missing_i y j 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_9 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (ri <> 0)) (PreH3 : (ri <> 0)) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@fst Z Z) (paper)))) (PreH6 : (((@fst Z Z) (paper)) <= 100)) (PreH7 : (1 <= ((@snd Z Z) (paper)))) (PreH8 : (((@snd Z Z) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@fst Z Z) (paper)) = a)) (PreH12 : (((@snd Z Z) (paper)) = b)) (PreH13 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH14 : (((@Zlength Z) (xs_spec)) = n)) (PreH15 : (((@Zlength Z) (ys_spec)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : (0 <= ri)) (PreH21 : (ri < 2)) (PreH22 : (0 <= rj)) (PreH23 : (rj <= 2)) (PreH24 : (0 <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (j * sizeof(INT)))) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.missing_i y j 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_10 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (ri <> 0)) (PreH3 : (ri <> 0)) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@fst Z Z) (paper)))) (PreH6 : (((@fst Z Z) (paper)) <= 100)) (PreH7 : (1 <= ((@snd Z Z) (paper)))) (PreH8 : (((@snd Z Z) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@fst Z Z) (paper)) = a)) (PreH12 : (((@snd Z Z) (paper)) = b)) (PreH13 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH14 : (((@Zlength Z) (xs_spec)) = n)) (PreH15 : (((@Zlength Z) (ys_spec)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : (0 <= ri)) (PreH21 : (ri < 2)) (PreH22 : (0 <= rj)) (PreH23 : (rj <= 2)) (PreH24 : (0 <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (j * sizeof(INT)))) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.missing_i x j 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_11 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (ri = 0)) (PreH3 : (ri = 0)) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@fst Z Z) (paper)))) (PreH6 : (((@fst Z Z) (paper)) <= 100)) (PreH7 : (1 <= ((@snd Z Z) (paper)))) (PreH8 : (((@snd Z Z) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@fst Z Z) (paper)) = a)) (PreH12 : (((@snd Z Z) (paper)) = b)) (PreH13 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH14 : (((@Zlength Z) (xs_spec)) = n)) (PreH15 : (((@Zlength Z) (ys_spec)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : (0 <= ri)) (PreH21 : (ri < 2)) (PreH22 : (0 <= rj)) (PreH23 : (rj <= 2)) (PreH24 : (0 <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((y + (j * sizeof(INT)))) # Int  |-> (Znth j ys_spec 0))
  **  (IntArray.missing_i y j 0 n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_12 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (ri = 0)) (PreH3 : (ri = 0)) (PreH4 : (rj < 2)) (PreH5 : (1 <= ((@fst Z Z) (paper)))) (PreH6 : (((@fst Z Z) (paper)) <= 100)) (PreH7 : (1 <= ((@snd Z Z) (paper)))) (PreH8 : (((@snd Z Z) (paper)) <= 100)) (PreH9 : (1 <= n)) (PreH10 : (n <= 100)) (PreH11 : (((@fst Z Z) (paper)) = a)) (PreH12 : (((@snd Z Z) (paper)) = b)) (PreH13 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH14 : (((@Zlength Z) (xs_spec)) = n)) (PreH15 : (((@Zlength Z) (ys_spec)) = n)) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH17 : (0 <= i)) (PreH18 : (i < j)) (PreH19 : (j < n)) (PreH20 : (0 <= ri)) (PreH21 : (ri < 2)) (PreH22 : (0 <= rj)) (PreH23 : (rj <= 2)) (PreH24 : (0 <= best)) (PreH25 : (best <= 20000)) (PreH26 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (((x + (j * sizeof(INT)))) # Int  |-> (Znth j xs_spec 0))
  **  (IntArray.missing_i x j 0 n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_13 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= (Znth i ys_spec 0)) ”
  &&  “ ((Znth i ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth i xs_spec 0)) ”
  &&  “ ((Znth i xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j ys_spec 0)) ”
  &&  “ ((Znth j ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j xs_spec 0)) ”
  &&  “ ((Znth j xs_spec 0) <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_14 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj = 0)) (PreH3 : (ri <> 0)) (PreH4 : (ri <> 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (1 <= (Znth i ys_spec 0)) ”
  &&  “ ((Znth i ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth i xs_spec 0)) ”
  &&  “ ((Znth i xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j xs_spec 0)) ”
  &&  “ ((Znth j xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j ys_spec 0)) ”
  &&  “ ((Znth j ys_spec 0) <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (ri <> 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Definition solver_partial_solve_wit_15 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj <> 0)) (PreH2 : (rj <> 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
|--
  “ (1 <= (Znth i xs_spec 0)) ”
  &&  “ ((Znth i xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth i ys_spec 0)) ”
  &&  “ ((Znth i ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j ys_spec 0)) ”
  &&  “ ((Znth j ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j xs_spec 0)) ”
  &&  “ ((Znth j xs_spec 0) <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  “ (rj <> 0) ”
  &&  “ (rj <> 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (IntArray.full x n xs_spec )
  **  (IntArray.full y n ys_spec )
.

Definition solver_partial_solve_wit_16 :=
forall (paper: (Z * Z)) (seals: (@list (Z * Z))) (x: Z) (y: Z) (n: Z) (a: Z) (b: Z) (xs_spec: (@list Z)) (ys_spec: (@list Z)) (i: Z) (j: Z) (ri: Z) (rj: Z) (best: Z)  `(Inhabited (Z * Z)) (PreH1 : (rj = 0)) (PreH2 : (rj = 0)) (PreH3 : (ri = 0)) (PreH4 : (ri = 0)) (PreH5 : (rj < 2)) (PreH6 : (1 <= ((@fst Z Z) (paper)))) (PreH7 : (((@fst Z Z) (paper)) <= 100)) (PreH8 : (1 <= ((@snd Z Z) (paper)))) (PreH9 : (((@snd Z Z) (paper)) <= 100)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (((@fst Z Z) (paper)) = a)) (PreH13 : (((@snd Z Z) (paper)) = b)) (PreH14 : (n = ((@Zlength (Z * Z)) (seals)))) (PreH15 : (((@Zlength Z) (xs_spec)) = n)) (PreH16 : (((@Zlength Z) (ys_spec)) = n)) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant))))))) (PreH18 : (0 <= i)) (PreH19 : (i < j)) (PreH20 : (j < n)) (PreH21 : (0 <= ri)) (PreH22 : (ri < 2)) (PreH23 : (0 <= rj)) (PreH24 : (rj <= 2)) (PreH25 : (0 <= best)) (PreH26 : (best <= 20000)) (PreH27 : (BestBefore paper seals i j ri rj best )),
  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
|--
  “ (1 <= (Znth i xs_spec 0)) ”
  &&  “ ((Znth i xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth i ys_spec 0)) ”
  &&  “ ((Znth i ys_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j xs_spec 0)) ”
  &&  “ ((Znth j xs_spec 0) <= 100) ”
  &&  “ (1 <= (Znth j ys_spec 0)) ”
  &&  “ ((Znth j ys_spec 0) <= 100) ”
  &&  “ (1 <= a) ”
  &&  “ (a <= 100) ”
  &&  “ (1 <= b) ”
  &&  “ (b <= 100) ”
  &&  “ (rj = 0) ”
  &&  “ (rj = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (ri = 0) ”
  &&  “ (rj < 2) ”
  &&  “ (1 <= ((@fst Z Z) (paper))) ”
  &&  “ (((@fst Z Z) (paper)) <= 100) ”
  &&  “ (1 <= ((@snd Z Z) (paper))) ”
  &&  “ (((@snd Z Z) (paper)) <= 100) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@fst Z Z) (paper)) = a) ”
  &&  “ (((@snd Z Z) (paper)) = b) ”
  &&  “ (n = ((@Zlength (Z * Z)) (seals))) ”
  &&  “ (((@Zlength Z) (xs_spec)) = n) ”
  &&  “ (((@Zlength Z) (ys_spec)) = n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((((((1 <= ((@fst Z Z) ((Znth k seals inhabitant)))) /\ (((@fst Z Z) ((Znth k seals inhabitant))) <= 100)) /\ (1 <= ((@snd Z Z) ((Znth k seals inhabitant))))) /\ (((@snd Z Z) ((Znth k seals inhabitant))) <= 100)) /\ ((Znth k xs_spec 0) = ((@fst Z Z) ((Znth k seals inhabitant))))) /\ ((Znth k ys_spec 0) = ((@snd Z Z) ((Znth k seals inhabitant)))))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= ri) ”
  &&  “ (ri < 2) ”
  &&  “ (0 <= rj) ”
  &&  “ (rj <= 2) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= 20000) ”
  &&  “ (BestBefore paper seals i j ri rj best ) ”
  &&  (IntArray.full y n ys_spec )
  **  (IntArray.full x n xs_spec )
.

Module Type VC_Correct.


Axiom proof_of_fits_safety_wit_1 : fits_safety_wit_1.
Axiom proof_of_fits_safety_wit_2 : fits_safety_wit_2.
Axiom proof_of_fits_safety_wit_3 : fits_safety_wit_3.
Axiom proof_of_fits_safety_wit_4 : fits_safety_wit_4.
Axiom proof_of_fits_safety_wit_5 : fits_safety_wit_5.
Axiom proof_of_fits_safety_wit_6 : fits_safety_wit_6.
Axiom proof_of_fits_safety_wit_7 : fits_safety_wit_7.
Axiom proof_of_fits_safety_wit_8 : fits_safety_wit_8.
Axiom proof_of_fits_safety_wit_9 : fits_safety_wit_9.
Axiom proof_of_fits_safety_wit_10 : fits_safety_wit_10.
Axiom proof_of_fits_safety_wit_11 : fits_safety_wit_11.
Axiom proof_of_fits_safety_wit_12 : fits_safety_wit_12.
Axiom proof_of_fits_safety_wit_13 : fits_safety_wit_13.
Axiom proof_of_fits_safety_wit_14 : fits_safety_wit_14.
Axiom proof_of_fits_safety_wit_15 : fits_safety_wit_15.
Axiom proof_of_fits_return_wit_1 : fits_return_wit_1.
Axiom proof_of_fits_return_wit_2 : fits_return_wit_2.
Axiom proof_of_fits_return_wit_3 : fits_return_wit_3.
Axiom proof_of_fits_return_wit_4 : fits_return_wit_4.
Axiom proof_of_fits_return_wit_5 : fits_return_wit_5.
Axiom proof_of_fits_return_wit_6 : fits_return_wit_6.
Axiom proof_of_fits_return_wit_7 : fits_return_wit_7.
Axiom proof_of_fits_return_wit_8 : fits_return_wit_8.
Axiom proof_of_fits_return_wit_9 : fits_return_wit_9.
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
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_safety_wit_58 : solver_safety_wit_58.
Axiom proof_of_solver_safety_wit_59 : solver_safety_wit_59.
Axiom proof_of_solver_safety_wit_60 : solver_safety_wit_60.
Axiom proof_of_solver_safety_wit_61 : solver_safety_wit_61.
Axiom proof_of_solver_safety_wit_62 : solver_safety_wit_62.
Axiom proof_of_solver_safety_wit_63 : solver_safety_wit_63.
Axiom proof_of_solver_safety_wit_64 : solver_safety_wit_64.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3.
Axiom proof_of_solver_entail_wit_5_4 : solver_entail_wit_5_4.
Axiom proof_of_solver_entail_wit_5_5 : solver_entail_wit_5_5.
Axiom proof_of_solver_entail_wit_5_6 : solver_entail_wit_5_6.
Axiom proof_of_solver_entail_wit_5_7 : solver_entail_wit_5_7.
Axiom proof_of_solver_entail_wit_5_8 : solver_entail_wit_5_8.
Axiom proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Axiom proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Axiom proof_of_solver_entail_wit_6_3 : solver_entail_wit_6_3.
Axiom proof_of_solver_entail_wit_6_4 : solver_entail_wit_6_4.
Axiom proof_of_solver_entail_wit_6_5 : solver_entail_wit_6_5.
Axiom proof_of_solver_entail_wit_6_6 : solver_entail_wit_6_6.
Axiom proof_of_solver_entail_wit_6_7 : solver_entail_wit_6_7.
Axiom proof_of_solver_entail_wit_6_8 : solver_entail_wit_6_8.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Axiom proof_of_solver_entail_wit_10_4 : solver_entail_wit_10_4.
Axiom proof_of_solver_entail_wit_10_5 : solver_entail_wit_10_5.
Axiom proof_of_solver_entail_wit_10_6 : solver_entail_wit_10_6.
Axiom proof_of_solver_entail_wit_10_7 : solver_entail_wit_10_7.
Axiom proof_of_solver_entail_wit_10_8 : solver_entail_wit_10_8.
Axiom proof_of_solver_entail_wit_10_9 : solver_entail_wit_10_9.
Axiom proof_of_solver_entail_wit_10_10 : solver_entail_wit_10_10.
Axiom proof_of_solver_entail_wit_10_11 : solver_entail_wit_10_11.
Axiom proof_of_solver_entail_wit_10_12 : solver_entail_wit_10_12.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.

End VC_Correct.
