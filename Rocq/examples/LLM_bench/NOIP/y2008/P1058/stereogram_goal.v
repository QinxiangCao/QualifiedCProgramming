From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Import stereogram_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2008.P1058 Require Import stereogram_c_program_spec.
Import stereogram_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2008.P1058.stereogram_lib.
Local Open Scope sac_scope.

(*----- Function cube_pixel -----*)

Definition cube_pixel_safety_wit_1 :=
forall (y: Z) (x: Z)  (PreH1 : (0 <= y)) (PreH2 : (y < 6)) (PreH3 : (0 <= x)) (PreH4 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_2 :=
forall (y: Z) (x: Z)  (PreH1 : (y = 0)) (PreH2 : (0 <= y)) (PreH3 : (y < 6)) (PreH4 : (0 <= x)) (PreH5 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_3 :=
forall (y: Z) (x: Z)  (PreH1 : (x > 4)) (PreH2 : (y = 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_4 :=
forall (y: Z) (x: Z)  (PreH1 : (x <= 4)) (PreH2 : (y = 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_5 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <= 4)) (PreH3 : (y = 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_6 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 4)) (PreH3 : (y = 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_7 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_8 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (45 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 45) ”
.

Definition cube_pixel_safety_wit_9 :=
forall (y: Z) (x: Z)  (PreH1 : (y <> 0)) (PreH2 : (0 <= y)) (PreH3 : (y < 6)) (PreH4 : (0 <= x)) (PreH5 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cube_pixel_safety_wit_10 :=
forall (y: Z) (x: Z)  (PreH1 : (y = 1)) (PreH2 : (y <> 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition cube_pixel_safety_wit_11 :=
forall (y: Z) (x: Z)  (PreH1 : (x > 5)) (PreH2 : (y = 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_12 :=
forall (y: Z) (x: Z)  (PreH1 : (x <= 5)) (PreH2 : (y = 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_13 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (x <= 5)) (PreH3 : (y = 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_14 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 5)) (PreH3 : (y = 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_15 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 5)) (PreH4 : (y = 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_16 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 5)) (PreH4 : (y = 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition cube_pixel_safety_wit_17 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition cube_pixel_safety_wit_18 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition cube_pixel_safety_wit_19 :=
forall (y: Z) (x: Z)  (PreH1 : (y <> 1)) (PreH2 : (y <> 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cube_pixel_safety_wit_20 :=
forall (y: Z) (x: Z)  (PreH1 : (y = 2)) (PreH2 : (y <> 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_21 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (y = 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_22 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_23 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_24 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition cube_pixel_safety_wit_25 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_26 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition cube_pixel_safety_wit_27 :=
forall (y: Z) (x: Z)  (PreH1 : (y <> 2)) (PreH2 : (y <> 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition cube_pixel_safety_wit_28 :=
forall (y: Z) (x: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_29 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (y = 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_30 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_31 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_32 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_33 :=
forall (y: Z) (x: Z)  (PreH1 : (x < 4)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (45 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 45) ”
.

Definition cube_pixel_safety_wit_34 :=
forall (y: Z) (x: Z)  (PreH1 : (x >= 4)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition cube_pixel_safety_wit_35 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_36 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition cube_pixel_safety_wit_37 :=
forall (y: Z) (x: Z)  (PreH1 : (y <> 3)) (PreH2 : (y <> 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition cube_pixel_safety_wit_38 :=
forall (y: Z) (x: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_39 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_40 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 0)) (PreH2 : (y = 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cube_pixel_safety_wit_41 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 1)) (PreH2 : (x <> 0)) (PreH3 : (y = 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (5 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 5) ”
.

Definition cube_pixel_safety_wit_42 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 1)) (PreH2 : (x <> 0)) (PreH3 : (y = 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition cube_pixel_safety_wit_43 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (y = 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (47 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 47) ”
.

Definition cube_pixel_safety_wit_44 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 5)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (y = 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition cube_pixel_safety_wit_45 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (124 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 124) ”
.

Definition cube_pixel_safety_wit_46 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (32 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 32) ”
.

Definition cube_pixel_safety_wit_47 :=
forall (y: Z) (x: Z)  (PreH1 : (y <> 4)) (PreH2 : (y <> 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cube_pixel_safety_wit_48 :=
forall (y: Z) (x: Z)  (PreH1 : (x < 2)) (PreH2 : (y <> 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cube_pixel_safety_wit_49 :=
forall (y: Z) (x: Z)  (PreH1 : (x >= 2)) (PreH2 : (y <> 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cube_pixel_safety_wit_50 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 2)) (PreH2 : (x >= 2)) (PreH3 : (y <> 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition cube_pixel_safety_wit_51 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 2)) (PreH2 : (x >= 2)) (PreH3 : (y <> 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_52 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (43 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 43) ”
.

Definition cube_pixel_safety_wit_53 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (45 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 45) ”
.

Definition cube_pixel_return_wit_1 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (y) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_1_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  (45 = (CubePixel (y) (x)))
.

Definition cube_pixel_return_wit_2 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 2)) (PreH2 : (x >= 2)) (PreH3 : (y <> 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 2)) (PreH2 : (x >= 2)) (PreH3 : (y <> 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (2))) ”
  &&  emp
).

Definition cube_pixel_return_wit_2_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 2)) (PreH2 : (x >= 2)) (PreH3 : (y <> 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  (43 = (CubePixel (y) (2)))
.

Definition cube_pixel_return_wit_3 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (6))) ”
  &&  emp
).

Definition cube_pixel_return_wit_3_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 2)) (PreH3 : (x >= 2)) (PreH4 : (y <> 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  (43 = (CubePixel (y) (6)))
.

Definition cube_pixel_return_wit_4 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x < 2)) (PreH2 : (y <> 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x < 2)) (PreH2 : (y <> 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (y) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_4_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x < 2)) (PreH2 : (y <> 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (0 = (CubePixel (y) (x)))
.

Definition cube_pixel_return_wit_5 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (4) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_5_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  (32 = (CubePixel (4) (x)))
.

Definition cube_pixel_return_wit_6 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (4) (6))) ”
  &&  emp
).

Definition cube_pixel_return_wit_6_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 5)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (y = 4)) (PreH6 : (y <> 3)) (PreH7 : (y <> 2)) (PreH8 : (y <> 1)) (PreH9 : (y <> 0)) (PreH10 : (0 <= y)) (PreH11 : (y < 6)) (PreH12 : (0 <= x)) (PreH13 : (x < 7)),
  (124 = (CubePixel (4) (6)))
.

Definition cube_pixel_return_wit_7 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 1)) (PreH2 : (x <> 0)) (PreH3 : (y = 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 1)) (PreH2 : (x <> 0)) (PreH3 : (y = 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (4) (1))) ”
  &&  emp
).

Definition cube_pixel_return_wit_7_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 1)) (PreH2 : (x <> 0)) (PreH3 : (y = 4)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  (47 = (CubePixel (4) (1)))
.

Definition cube_pixel_return_wit_8 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (y = 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (y = 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (4) (5))) ”
  &&  emp
).

Definition cube_pixel_return_wit_8_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (y = 4)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  (47 = (CubePixel (4) (5)))
.

Definition cube_pixel_return_wit_9 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (4) (0))) ”
  &&  emp
).

Definition cube_pixel_return_wit_9_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 4)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (0 = (CubePixel (4) (0)))
.

Definition cube_pixel_return_wit_10 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (3) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_10_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  (32 = (CubePixel (3) (x)))
.

Definition cube_pixel_return_wit_11 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (3) (6))) ”
  &&  emp
).

Definition cube_pixel_return_wit_11_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x >= 4)) (PreH3 : (x <> 4)) (PreH4 : (x <> 0)) (PreH5 : (y = 3)) (PreH6 : (y <> 2)) (PreH7 : (y <> 1)) (PreH8 : (y <> 0)) (PreH9 : (0 <= y)) (PreH10 : (y < 6)) (PreH11 : (0 <= x)) (PreH12 : (x < 7)),
  (124 = (CubePixel (3) (6)))
.

Definition cube_pixel_return_wit_12 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x < 4)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x < 4)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (3) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_12_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x < 4)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 3)) (PreH5 : (y <> 2)) (PreH6 : (y <> 1)) (PreH7 : (y <> 0)) (PreH8 : (0 <= y)) (PreH9 : (y < 6)) (PreH10 : (0 <= x)) (PreH11 : (x < 7)),
  (45 = (CubePixel (3) (x)))
.

Definition cube_pixel_return_wit_13 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (3) (0))) ”
  &&  emp
).

Definition cube_pixel_return_wit_13_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 3)) (PreH3 : (y <> 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  (43 = (CubePixel (3) (0)))
.

Definition cube_pixel_return_wit_14 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (3) (4))) ”
  &&  emp
).

Definition cube_pixel_return_wit_14_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 3)) (PreH4 : (y <> 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (43 = (CubePixel (3) (4)))
.

Definition cube_pixel_return_wit_15 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (2) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_15_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (32 = (CubePixel (2) (x)))
.

Definition cube_pixel_return_wit_16 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (2) (6))) ”
  &&  emp
).

Definition cube_pixel_return_wit_16_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 6)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (y = 2)) (PreH5 : (y <> 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (43 = (CubePixel (2) (6)))
.

Definition cube_pixel_return_wit_17 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (2) (0))) ”
  &&  emp
).

Definition cube_pixel_return_wit_17_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (y = 2)) (PreH3 : (y <> 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  (124 = (CubePixel (2) (0)))
.

Definition cube_pixel_return_wit_18 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (2) (4))) ”
  &&  emp
).

Definition cube_pixel_return_wit_18_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (y = 2)) (PreH4 : (y <> 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  (124 = (CubePixel (2) (4)))
.

Definition cube_pixel_return_wit_19 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (32 = (CubePixel (1) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_19_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (32 = (CubePixel (1) (x)))
.

Definition cube_pixel_return_wit_20 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  TT && emp 
|--
  “ (47 = (CubePixel (1) (5))) ”
  &&  emp
).

Definition cube_pixel_return_wit_20_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 5)) (PreH2 : (x <> 4)) (PreH3 : (x <> 0)) (PreH4 : (x <= 5)) (PreH5 : (y = 1)) (PreH6 : (y <> 0)) (PreH7 : (0 <= y)) (PreH8 : (y < 6)) (PreH9 : (0 <= x)) (PreH10 : (x < 7)),
  (47 = (CubePixel (1) (5)))
.

Definition cube_pixel_return_wit_21 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 5)) (PreH3 : (y = 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 5)) (PreH3 : (y = 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (1) (0))) ”
  &&  emp
).

Definition cube_pixel_return_wit_21_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 5)) (PreH3 : (y = 1)) (PreH4 : (y <> 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  (124 = (CubePixel (1) (0)))
.

Definition cube_pixel_return_wit_22 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 5)) (PreH4 : (y = 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 5)) (PreH4 : (y = 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  TT && emp 
|--
  “ (124 = (CubePixel (1) (4))) ”
  &&  emp
).

Definition cube_pixel_return_wit_22_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 5)) (PreH4 : (y = 1)) (PreH5 : (y <> 0)) (PreH6 : (0 <= y)) (PreH7 : (y < 6)) (PreH8 : (0 <= x)) (PreH9 : (x < 7)),
  (124 = (CubePixel (1) (4)))
.

Definition cube_pixel_return_wit_23 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x > 5)) (PreH2 : (y = 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x > 5)) (PreH2 : (y = 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (1) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_23_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x > 5)) (PreH2 : (y = 1)) (PreH3 : (y <> 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  (0 = (CubePixel (1) (x)))
.

Definition cube_pixel_return_wit_24 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (45 = (CubePixel (0) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_24_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  (45 = (CubePixel (0) (x)))
.

Definition cube_pixel_return_wit_25 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 4)) (PreH3 : (y = 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 4)) (PreH3 : (y = 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (0) (0))) ”
  &&  emp
).

Definition cube_pixel_return_wit_25_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 0)) (PreH2 : (x <= 4)) (PreH3 : (y = 0)) (PreH4 : (0 <= y)) (PreH5 : (y < 6)) (PreH6 : (0 <= x)) (PreH7 : (x < 7)),
  (43 = (CubePixel (0) (0)))
.

Definition cube_pixel_return_wit_26 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  TT && emp 
|--
  “ (43 = (CubePixel (0) (4))) ”
  &&  emp
).

Definition cube_pixel_return_wit_26_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 0)) (PreH3 : (x <= 4)) (PreH4 : (y = 0)) (PreH5 : (0 <= y)) (PreH6 : (y < 6)) (PreH7 : (0 <= x)) (PreH8 : (x < 7)),
  (43 = (CubePixel (0) (4)))
.

Definition cube_pixel_return_wit_27 :=
(
forall (y: Z) (x: Z)  (PreH1 : (x > 4)) (PreH2 : (y = 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (y) (x))) ”
  &&  emp
) \/
(
forall (y: Z) (x: Z)  (PreH1 : (x > 4)) (PreH2 : (y = 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  TT && emp 
|--
  “ (0 = (CubePixel (0) (x))) ”
  &&  emp
).

Definition cube_pixel_return_wit_27_split_goal_1 :=
forall (y: Z) (x: Z)  (PreH1 : (x > 4)) (PreH2 : (y = 0)) (PreH3 : (0 <= y)) (PreH4 : (y < 6)) (PreH5 : (0 <= x)) (PreH6 : (x < 7)),
  (0 = (CubePixel (0) (x)))
.

(*----- Function stereo_cube -----*)

Definition stereo_cube_safety_wit_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (((@Zlength Z) (old)) = (width * height ))),
  ((( &( "dy" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray.full canvas (width * height ) old )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_cube_safety_wit_2 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (0 <= dy)) (PreH10 : (dy <= 6)) (PreH11 : (((@Zlength Z) (old)) = (width * height ))) (PreH12 : (((@Zlength Z) (out)) = (width * height ))) (PreH13 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (6 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 6) ”
.

Definition stereo_cube_safety_wit_3 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy < 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  ((( &( "dx" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_cube_safety_wit_4 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (0 <= dy)) (PreH10 : (dy < 6)) (PreH11 : (0 <= dx)) (PreH12 : (dx <= 7)) (PreH13 : (((@Zlength Z) (old)) = (width * height ))) (PreH14 : (((@Zlength Z) (out)) = (width * height ))) (PreH15 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (7 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 7) ”
.

Definition stereo_cube_safety_wit_5 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (0 <= dy)) (PreH10 : (dy < 6)) (PreH11 : (0 <= dx)) (PreH12 : (dx < 7)) (PreH13 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH14 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH15 : (pixel = (CubePixel (dy) (dx)))) (PreH16 : (((@Zlength Z) (old)) = (width * height ))) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_cube_safety_wit_6 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((((y + dy ) * width ) + x ) + dx ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((y + dy ) * width ) + x ) + dx )) ”
.

Definition stereo_cube_safety_wit_7 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((((y + dy ) * width ) + x ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((y + dy ) * width ) + x )) ”
.

Definition stereo_cube_safety_wit_8 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((y + dy ) * width ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((y + dy ) * width )) ”
.

Definition stereo_cube_safety_wit_9 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((y + dy ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (y + dy )) ”
.

Definition stereo_cube_safety_wit_10 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) ((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)) )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
|--
  “ ((dx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dx + 1 )) ”
.

Definition stereo_cube_safety_wit_11 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) ((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)) )
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_cube_safety_wit_12 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel = 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((dx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dx + 1 )) ”
.

Definition stereo_cube_safety_wit_13 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel = 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  ((( &( "pixel" ) )) # Int  |-> pixel)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_cube_safety_wit_14 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx >= 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((dy + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dy + 1 )) ”
.

Definition stereo_cube_safety_wit_15 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx >= 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "dy" ) )) # Int  |-> dy)
  **  ((( &( "dx" ) )) # Int  |-> dx)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_cube_entail_wit_1 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (((@Zlength Z) (old)) = (width * height ))),
  (IntArray.full canvas (width * height ) old )
|--
  EX (out: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 6) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out (width * height ) width x y (7 * 0 ) ) ”
  &&  (IntArray.full canvas (width * height ) out )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (((@Zlength Z) (old)) = (width * height ))),
  TT && emp 
|--
  “ (SpriteOverlaySized old old (width * height ) width x y (7 * 0 ) ) ”
  &&  emp
).

Definition stereo_cube_entail_wit_1_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z)  (PreH1 : (7 <= width)) (PreH2 : (width <= 301)) (PreH3 : (6 <= height)) (PreH4 : (height <= 401)) (PreH5 : (0 <= x)) (PreH6 : ((x + 6 ) < width)) (PreH7 : (0 <= y)) (PreH8 : ((y + 5 ) < height)) (PreH9 : (((@Zlength Z) (old)) = (width * height ))),
  (SpriteOverlaySized old old (width * height ) width x y (7 * 0 ) )
.

Definition stereo_cube_entail_wit_2 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy < 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 7) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y ((7 * dy ) + 0 ) ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy < 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  TT && emp 
|--
  “ (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + 0 ) ) ”
  &&  emp
).

Definition stereo_cube_entail_wit_2_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy < 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + 0 ) )
.

Definition stereo_cube_entail_wit_3 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (retval: Z)  (PreH1 : (retval = (CubePixel (dy) (dx)))) (PreH2 : (dx < 7)) (PreH3 : (7 <= width)) (PreH4 : (width <= 301)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (0 <= x)) (PreH8 : ((x + 6 ) < width)) (PreH9 : (0 <= y)) (PreH10 : ((y + 5 ) < height)) (PreH11 : (0 <= dy)) (PreH12 : (dy < 6)) (PreH13 : (0 <= dx)) (PreH14 : (dx <= 7)) (PreH15 : (((@Zlength Z) (old)) = (width * height ))) (PreH16 : (((@Zlength Z) (out)) = (width * height ))) (PreH17 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= dx) ”
  &&  “ (dx < 7) ”
  &&  “ (0 <= ((((y + dy ) * width ) + x ) + dx )) ”
  &&  “ (((((y + dy ) * width ) + x ) + dx ) < (width * height )) ”
  &&  “ (retval = (CubePixel (dy) (dx))) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y ((7 * dy ) + dx ) ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (retval: Z)  (PreH1 : (retval = (CubePixel (dy) (dx)))) (PreH2 : (dx < 7)) (PreH3 : (7 <= width)) (PreH4 : (width <= 301)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (0 <= x)) (PreH8 : ((x + 6 ) < width)) (PreH9 : (0 <= y)) (PreH10 : ((y + 5 ) < height)) (PreH11 : (0 <= dy)) (PreH12 : (dy < 6)) (PreH13 : (0 <= dx)) (PreH14 : (dx <= 7)) (PreH15 : (((@Zlength Z) (old)) = (width * height ))) (PreH16 : (((@Zlength Z) (out)) = (width * height ))) (PreH17 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  TT && emp 
|--
  “ (((((y + dy ) * width ) + x ) + dx ) < (width * height )) ”
  &&  emp
).

Definition stereo_cube_entail_wit_3_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (retval: Z)  (PreH1 : (retval = (CubePixel (dy) (dx)))) (PreH2 : (dx < 7)) (PreH3 : (7 <= width)) (PreH4 : (width <= 301)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (0 <= x)) (PreH8 : ((x + 6 ) < width)) (PreH9 : (0 <= y)) (PreH10 : ((y + 5 ) < height)) (PreH11 : (0 <= dy)) (PreH12 : (dy < 6)) (PreH13 : (0 <= dx)) (PreH14 : (dx <= 7)) (PreH15 : (((@Zlength Z) (old)) = (width * height ))) (PreH16 : (((@Zlength Z) (out)) = (width * height ))) (PreH17 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (((((y + dy ) * width ) + x ) + dx ) < (width * height ))
.

Definition stereo_cube_entail_wit_4_1 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) ((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)) )
|--
  EX (out_2: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= (dx + 1 )) ”
  &&  “ ((dx + 1 ) <= 7) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  TT && emp 
|--
  “ (SpriteOverlaySized old ((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)) (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)))) = (width * height )) ”
  &&  emp
).

Definition stereo_cube_entail_wit_4_1_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (SpriteOverlaySized old ((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)) (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) )
.

Definition stereo_cube_entail_wit_4_1_split_goal_2 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (((@Zlength Z) (((@replace_Znth Z) (((((y + dy ) * width ) + x ) + dx )) (pixel) (out)))) = (width * height ))
.

Definition stereo_cube_entail_wit_4_2 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel = 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= (dx + 1 )) ”
  &&  “ ((dx + 1 ) <= 7) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel = 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  TT && emp 
|--
  “ (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) ) ”
  &&  emp
).

Definition stereo_cube_entail_wit_4_2_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel = 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + (dx + 1 ) ) )
.

Definition stereo_cube_entail_wit_5 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx >= 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= (dy + 1 )) ”
  &&  “ ((dy + 1 ) <= 6) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y (7 * (dy + 1 ) ) ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx >= 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  TT && emp 
|--
  “ (SpriteOverlaySized old out (width * height ) width x y (7 * (dy + 1 ) ) ) ”
  &&  emp
).

Definition stereo_cube_entail_wit_5_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx >= 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (SpriteOverlaySized old out (width * height ) width x y (7 * (dy + 1 ) ) )
.

Definition stereo_cube_return_wit_1 :=
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy >= 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out_2 (width * height ) width x y 42 ) ”
  &&  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy >= 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  TT && emp 
|--
  “ (SpriteOverlaySized old out (width * height ) width x y 42 ) ”
  &&  emp
).

Definition stereo_cube_return_wit_1_split_goal_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (out: (@list Z)) (dy: Z)  (PreH1 : (dy >= 6)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy <= 6)) (PreH12 : (((@Zlength Z) (old)) = (width * height ))) (PreH13 : (((@Zlength Z) (out)) = (width * height ))) (PreH14 : (SpriteOverlaySized old out (width * height ) width x y (7 * dy ) )),
  (SpriteOverlaySized old out (width * height ) width x y 42 )
.

Definition stereo_cube_partial_solve_wit_1 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z)  (PreH1 : (dx < 7)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx <= 7)) (PreH14 : (((@Zlength Z) (old)) = (width * height ))) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) out )
|--
  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= dx) ”
  &&  “ (dx < 7) ”
  &&  “ (dx < 7) ”
  &&  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= dx) ”
  &&  “ (dx <= 7) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) ) ”
  &&  (IntArray.full canvas (width * height ) out )
.

Definition stereo_cube_partial_solve_wit_2 :=
forall (old: (@list Z)) (width: Z) (height: Z) (x: Z) (y: Z) (canvas: Z) (out: (@list Z)) (dy: Z) (dx: Z) (pixel: Z)  (PreH1 : (pixel <> 0)) (PreH2 : (7 <= width)) (PreH3 : (width <= 301)) (PreH4 : (6 <= height)) (PreH5 : (height <= 401)) (PreH6 : (0 <= x)) (PreH7 : ((x + 6 ) < width)) (PreH8 : (0 <= y)) (PreH9 : ((y + 5 ) < height)) (PreH10 : (0 <= dy)) (PreH11 : (dy < 6)) (PreH12 : (0 <= dx)) (PreH13 : (dx < 7)) (PreH14 : (0 <= ((((y + dy ) * width ) + x ) + dx ))) (PreH15 : (((((y + dy ) * width ) + x ) + dx ) < (width * height ))) (PreH16 : (pixel = (CubePixel (dy) (dx)))) (PreH17 : (((@Zlength Z) (old)) = (width * height ))) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) )),
  (IntArray.full canvas (width * height ) out )
|--
  “ (pixel <> 0) ”
  &&  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= x) ”
  &&  “ ((x + 6 ) < width) ”
  &&  “ (0 <= y) ”
  &&  “ ((y + 5 ) < height) ”
  &&  “ (0 <= dy) ”
  &&  “ (dy < 6) ”
  &&  “ (0 <= dx) ”
  &&  “ (dx < 7) ”
  &&  “ (0 <= ((((y + dy ) * width ) + x ) + dx )) ”
  &&  “ (((((y + dy ) * width ) + x ) + dx ) < (width * height )) ”
  &&  “ (pixel = (CubePixel (dy) (dx))) ”
  &&  “ (((@Zlength Z) (old)) = (width * height )) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SpriteOverlaySized old out (width * height ) width x y ((7 * dy ) + dx ) ) ”
  &&  (((canvas + (((((y + dy ) * width ) + x ) + dx ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i canvas ((((y + dy ) * width ) + x ) + dx ) 0 (width * height ) out )
.

(*----- Function stereo_height -----*)

Definition stereo_height_safety_wit_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (((@Zlength (@list Z)) (hs)) = m)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "height" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  (IntArray2.full heights m n hs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_height_safety_wit_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (((@Zlength (@list Z)) (hs)) = m)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Int  |-> 0)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  (IntArray2.full heights m n hs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_height_safety_wit_3 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (height: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_height_safety_wit_4 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 )) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 )) ”
).

Definition stereo_height_safety_wit_4_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= INT_MAX) ”
.

Definition stereo_height_safety_wit_4_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((INT_MIN) <= (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 )) ”
.

Definition stereo_height_safety_wit_5 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) )) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) )) ”
).

Definition stereo_height_safety_wit_5_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) <= INT_MAX) ”
.

Definition stereo_height_safety_wit_5_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((INT_MIN) <= ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) )) ”
.

Definition stereo_height_safety_wit_6 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((2 * ((m - 1 ) - i ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((m - 1 ) - i ) )) ”
.

Definition stereo_height_safety_wit_7 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (((m - 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((m - 1 ) - i )) ”
.

Definition stereo_height_safety_wit_8 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition stereo_height_safety_wit_9 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) )) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) )) ”
).

Definition stereo_height_safety_wit_9_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition stereo_height_safety_wit_9_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((INT_MIN) <= (3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) )) ”
.

Definition stereo_height_safety_wit_10 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * n ) + j )) ”
.

Definition stereo_height_safety_wit_11 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ ((i * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * n )) ”
.

Definition stereo_height_safety_wit_12 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition stereo_height_safety_wit_13 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition stereo_height_safety_wit_14 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_height_safety_wit_15 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition stereo_height_safety_wit_16 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition stereo_height_safety_wit_17 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_height_safety_wit_18 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition stereo_height_safety_wit_19 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "top" ) )) # Int  |-> (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_height_safety_wit_20 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition stereo_height_safety_wit_21 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  (IntArray2.full heights m n hs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_height_entail_wit_1 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (((@Zlength (@list Z)) (hs)) = m)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  (IntArray2.full heights m n hs )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 401) ”
  &&  “ (SceneHeight hs m n (0 * n ) 0 ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (((@Zlength (@list Z)) (hs)) = m)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  TT && emp 
|--
  “ (SceneHeight hs m n (0 * n ) 0 ) ”
  &&  emp
).

Definition stereo_height_entail_wit_1_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (((@Zlength (@list Z)) (hs)) = m)) (PreH6 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  (SceneHeight hs m n (0 * n ) 0 )
.

Definition stereo_height_entail_wit_2 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (height: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  (IntArray2.full heights m n hs )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n ((i * n ) + 0 ) height ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (height: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  TT && emp 
|--
  “ (SceneHeight hs m n ((i * n ) + 0 ) height ) ”
  &&  emp
).

Definition stereo_height_entail_wit_2_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (height: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  (SceneHeight hs m n ((i * n ) + 0 ) height )
.

Definition stereo_height_entail_wit_3_1 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 )) ”
  &&  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= 401) ”
  &&  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) ) ”
  &&  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= 401) ”
  &&  (IntArray2.full heights m n hs )
).

Definition stereo_height_entail_wit_3_1_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) (((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) ) ”
.

Definition stereo_height_entail_wit_3_1_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= 401) ”
.

Definition stereo_height_entail_wit_3_1_split_goal_spatial :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) > height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  (IntArray2.full heights m n hs )
.

Definition stereo_height_entail_wit_3_2 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH2 : (j < n)) (PreH3 : (1 <= m)) (PreH4 : (m <= 50)) (PreH5 : (1 <= n)) (PreH6 : (n <= 50)) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (0 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (0 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) height ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) height ) ”
  &&  (IntArray2.full heights m n hs )
).

Definition stereo_height_entail_wit_3_2_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneHeight hs m n ((i * n ) + (j + 1 ) ) height ) ”
.

Definition stereo_height_entail_wit_3_2_split_goal_spatial :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : ((((3 * ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) ) + (2 * ((m - 1 ) - i ) ) ) + 3 ) <= height)) (PreH4 : (j < n)) (PreH5 : (1 <= m)) (PreH6 : (m <= 50)) (PreH7 : (1 <= n)) (PreH8 : (n <= 50)) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j <= n)) (PreH16 : (0 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  (IntArray2.full heights m n hs )
.

Definition stereo_height_entail_wit_4 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (IntArray2.full heights m n hs )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n ((i + 1 ) * n ) height ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  TT && emp 
|--
  “ (SceneHeight hs m n ((i + 1 ) * n ) height ) ”
  &&  emp
).

Definition stereo_height_entail_wit_4_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (j: Z) (height: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (SceneHeight hs m n ((i + 1 ) * n ) height )
.

Definition stereo_height_return_wit_1 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (height: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  (IntArray2.full heights m n hs )
|--
  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  (IntArray2.full heights m n hs )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (height: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  TT && emp 
|--
  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (6 <= height) ”
  &&  emp
).

Definition stereo_height_return_wit_1_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (height: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  (SceneHeight hs m n (m * n ) height )
.

Definition stereo_height_return_wit_1_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (i: Z) (height: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (i * n ) height )),
  (6 <= height)
.

Definition stereo_height_partial_solve_wit_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (i: Z) (j: Z) (height: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : (0 <= height)) (PreH14 : (height <= 401)) (PreH15 : (SceneHeight hs m n ((i * n ) + j ) height )),
  (IntArray2.full heights m n hs )
|--
  “ (j < n) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ (0 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n ((i * n ) + j ) height ) ”
  &&  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
.

(*----- Function stereo_render -----*)

Definition stereo_render_safety_wit_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ ((((4 * n ) + (2 * m ) ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((4 * n ) + (2 * m ) ) + 1 )) ”
.

Definition stereo_render_safety_wit_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ (((4 * n ) + (2 * m ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((4 * n ) + (2 * m ) )) ”
.

Definition stereo_render_safety_wit_3 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition stereo_render_safety_wit_4 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ ((4 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * n )) ”
.

Definition stereo_render_safety_wit_5 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition stereo_render_safety_wit_6 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition stereo_render_safety_wit_7 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "width" ) )) # Int  |->_)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_8 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> (((4 * n ) + (2 * m ) ) + 1 ))
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_render_safety_wit_9 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i <= (width * height ))) (PreH11 : (6 <= height)) (PreH12 : (height <= 401)) (PreH13 : (SceneHeight hs m n (m * n ) height )) (PreH14 : (((@Zlength Z) (done)) = i)) (PreH15 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
  **  (IntArray.undef_seg canvas i (width * height ) )
|--
  “ ((width * height ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (width * height )) ”
.

Definition stereo_render_safety_wit_10 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
  **  (IntArray.undef_seg canvas i (width * height ) )
|--
  “ (46 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 46) ”
.

Definition stereo_render_safety_wit_11 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (IntArray.seg canvas 0 (i + 1 ) ((@app Z) (done) (((@cons Z) (46) ((@nil Z))))) )
  **  (IntArray.undef_seg canvas (i + 1 ) (width * height ) )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition stereo_render_safety_wit_12 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (IntArray.seg canvas 0 (i + 1 ) ((@app Z) (done) (((@cons Z) (46) ((@nil Z))))) )
  **  (IntArray.undef_seg canvas (i + 1 ) (width * height ) )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_13 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
  **  (IntArray.undef_seg canvas i (width * height ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_render_safety_wit_14 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SceneCanvasSized hs out (width * height ) m n i 0 0 )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_render_safety_wit_15 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  ((( &( "z" ) )) # Int  |->_)
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition stereo_render_safety_wit_16 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= z)) (PreH14 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH15 : (6 <= height)) (PreH16 : (height <= 401)) (PreH17 : (SceneHeight hs m n (m * n ) height )) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((i * n ) + j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((i * n ) + j )) ”
.

Definition stereo_render_safety_wit_17 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= z)) (PreH14 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH15 : (6 <= height)) (PreH16 : (height <= 401)) (PreH17 : (SceneHeight hs m n (m * n ) height )) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((i * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i * n )) ”
.

Definition stereo_render_safety_wit_18 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((2 * ((m - 1 ) - i ) ) + (3 * z ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * ((m - 1 ) - i ) ) + (3 * z ) )) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((2 * ((m - 1 ) - i ) ) + (3 * z ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * ((m - 1 ) - i ) ) + (3 * z ) )) ”
).

Definition stereo_render_safety_wit_18_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((2 * ((m - 1 ) - i ) ) + (3 * z ) ) <= INT_MAX) ”
.

Definition stereo_render_safety_wit_18_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((INT_MIN) <= ((2 * ((m - 1 ) - i ) ) + (3 * z ) )) ”
.

Definition stereo_render_safety_wit_19 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((3 * z ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * z )) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((3 * z ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (3 * z )) ”
).

Definition stereo_render_safety_wit_19_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((3 * z ) <= INT_MAX) ”
.

Definition stereo_render_safety_wit_19_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((INT_MIN) <= (3 * z )) ”
.

Definition stereo_render_safety_wit_20 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((2 * ((m - 1 ) - i ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((m - 1 ) - i ) )) ”
.

Definition stereo_render_safety_wit_21 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((m - 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((m - 1 ) - i )) ”
.

Definition stereo_render_safety_wit_22 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition stereo_render_safety_wit_23 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((2 * ((m - 1 ) - i ) ) + (4 * j ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * ((m - 1 ) - i ) ) + (4 * j ) )) ”
.

Definition stereo_render_safety_wit_24 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((4 * j ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (4 * j )) ”
.

Definition stereo_render_safety_wit_25 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((2 * ((m - 1 ) - i ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * ((m - 1 ) - i ) )) ”
.

Definition stereo_render_safety_wit_26 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (((m - 1 ) - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((m - 1 ) - i )) ”
.

Definition stereo_render_safety_wit_27 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((m - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (m - 1 )) ”
.

Definition stereo_render_safety_wit_28 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition stereo_render_safety_wit_29 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_30 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition stereo_render_safety_wit_31 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition stereo_render_safety_wit_32 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_33 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition stereo_render_safety_wit_34 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH2 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH3 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (IntArray.full canvas (width * height ) out_2 )
  **  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ ((z + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (z + 1 )) ”
.

Definition stereo_render_safety_wit_35 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH2 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH3 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (IntArray.full canvas (width * height ) out_2 )
  **  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_36 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition stereo_render_safety_wit_37 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_safety_wit_38 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition stereo_render_safety_wit_39 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition stereo_render_entail_wit_1 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  (IntArray2.full heights m n hs )
  **  (IntArray.undef_full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
|--
  EX (done: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ ((((4 * n ) + (2 * m ) ) + 1 ) = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((((4 * n ) + (2 * m ) ) + 1 ) * height )) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (done)) = 0) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> (((@Znth Z) (q) (done) (0)) = 46)) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 0 done )
  **  (IntArray.undef_seg canvas 0 ((((4 * n ) + (2 * m ) ) + 1 ) * height ) )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < 0)) -> (((@Znth Z) (q) ((@nil Z)) (0)) = 46)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition stereo_render_entail_wit_1_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  forall (q : Z), (((0 <= q) /\ (q < 0)) -> (((@Znth Z) (q) ((@nil Z)) (0)) = 46))
.

Definition stereo_render_entail_wit_1_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z)  (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (6 <= height)) (PreH6 : (height <= 401)) (PreH7 : (SceneHeight hs m n (m * n ) height )) (PreH8 : (((@Zlength (@list Z)) (hs)) = m)) (PreH9 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition stereo_render_entail_wit_2 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (IntArray.seg canvas 0 (i + 1 ) ((@app Z) (done) (((@cons Z) (46) ((@nil Z))))) )
  **  (IntArray.undef_seg canvas (i + 1 ) (width * height ) )
  **  (IntArray2.full heights m n hs )
|--
  EX (done_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (width * height )) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (done_2)) = (i + 1 )) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> (((@Znth Z) (q) (done_2) (0)) = 46)) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 (i + 1 ) done_2 )
  **  (IntArray.undef_seg canvas (i + 1 ) (width * height ) )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  TT && emp 
|--
  “ forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> (((@Znth Z) (q) (((@app Z) (done) (((@cons Z) (46) ((@nil Z)))))) (0)) = 46)) ”
  &&  “ (((@Zlength Z) (((@app Z) (done) (((@cons Z) (46) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition stereo_render_entail_wit_2_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  forall (q : Z), (((0 <= q) /\ (q < (i + 1 ))) -> (((@Znth Z) (q) (((@app Z) (done) (((@cons Z) (46) ((@nil Z)))))) (0)) = 46))
.

Definition stereo_render_entail_wit_2_split_goal_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (((@Zlength Z) (((@app Z) (done) (((@cons Z) (46) ((@nil Z))))))) = (i + 1 ))
.

Definition stereo_render_entail_wit_3 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
  **  (IntArray.undef_seg canvas i (width * height ) )
|--
  EX (out: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out (width * height ) m n 0 0 0 ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  TT && emp 
|--
  “ (SceneCanvasSized hs done ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n 0 0 0 ) ”
  &&  emp
).

Definition stereo_render_entail_wit_3_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (SceneCanvasSized hs done ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n 0 0 0 )
.

Definition stereo_render_entail_wit_4 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SceneCanvasSized hs out (width * height ) m n i 0 0 )),
  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out_2 (width * height ) m n i 0 0 ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out_2 )
.

Definition stereo_render_entail_wit_5 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0))) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out_2 (width * height ) m n i j 0 ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  TT && emp 
|--
  “ (0 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0))) ”
  &&  emp
).

Definition stereo_render_entail_wit_5_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  (0 <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))
.

Definition stereo_render_entail_wit_6 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH2 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH3 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (IntArray.full canvas (width * height ) out_2 )
  **  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  EX (out_3: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= (z + 1 )) ”
  &&  “ ((z + 1 ) <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0))) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out_3)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out_3 (width * height ) m n i j (z + 1 ) ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out_3 )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH4 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH5 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH6 : (1 <= m)) (PreH7 : (m <= 50)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH11 : (((@Zlength (@list Z)) (hs)) = m)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH14 : (0 <= i)) (PreH15 : (i < m)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= z)) (PreH19 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH20 : (6 <= height)) (PreH21 : (height <= 401)) (PreH22 : (SceneHeight hs m n (m * n ) height )) (PreH23 : (((@Zlength Z) (out)) = (width * height ))) (PreH24 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneCanvasSized hs out_2 ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n i j (z + 1 ) ) ”
  &&  (IntArray2.full heights m n hs )
).

Definition stereo_render_entail_wit_6_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH4 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH5 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH6 : (1 <= m)) (PreH7 : (m <= 50)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH11 : (((@Zlength (@list Z)) (hs)) = m)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH14 : (0 <= i)) (PreH15 : (i < m)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= z)) (PreH19 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH20 : (6 <= height)) (PreH21 : (height <= 401)) (PreH22 : (SceneHeight hs m n (m * n ) height )) (PreH23 : (((@Zlength Z) (out)) = (width * height ))) (PreH24 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneCanvasSized hs out_2 ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n i j (z + 1 ) ) ”
.

Definition stereo_render_entail_wit_6_split_goal_spatial :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z) (out_2: (@list Z))  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (((@Zlength Z) (out_2)) = (width * height ))) (PreH4 : (SpriteOverlaySized out out_2 (width * height ) width ((2 * ((m - 1 ) - i ) ) + (4 * j ) ) ((2 * ((m - 1 ) - i ) ) + (3 * z ) ) 42 )) (PreH5 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH6 : (1 <= m)) (PreH7 : (m <= 50)) (PreH8 : (1 <= n)) (PreH9 : (n <= 50)) (PreH10 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH11 : (((@Zlength (@list Z)) (hs)) = m)) (PreH12 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH14 : (0 <= i)) (PreH15 : (i < m)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= z)) (PreH19 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH20 : (6 <= height)) (PreH21 : (height <= 401)) (PreH22 : (SceneHeight hs m n (m * n ) height )) (PreH23 : (((@Zlength Z) (out)) = (width * height ))) (PreH24 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  (IntArray2.full heights m n hs )
.

Definition stereo_render_entail_wit_7 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out_2 (width * height ) m n i (j + 1 ) 0 ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneCanvasSized hs out ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n i (j + 1 ) 0 ) ”
  &&  (IntArray2.full heights m n hs )
).

Definition stereo_render_entail_wit_7_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  “ (SceneCanvasSized hs out ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n i (j + 1 ) 0 ) ”
.

Definition stereo_render_entail_wit_7_split_goal_spatial :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH3 : (z >= ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH4 : (1 <= m)) (PreH5 : (m <= 50)) (PreH6 : (1 <= n)) (PreH7 : (n <= 50)) (PreH8 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH9 : (((@Zlength (@list Z)) (hs)) = m)) (PreH10 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH12 : (0 <= i)) (PreH13 : (i < m)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= z)) (PreH17 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH18 : (6 <= height)) (PreH19 : (height <= 401)) (PreH20 : (SceneHeight hs m n (m * n ) height )) (PreH21 : (((@Zlength Z) (out)) = (width * height ))) (PreH22 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
|--
  (IntArray2.full heights m n hs )
.

Definition stereo_render_entail_wit_8 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out_2)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out_2 (width * height ) m n (i + 1 ) 0 0 ) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out_2 )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  TT && emp 
|--
  “ (SceneCanvasSized hs out ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n (i + 1 ) 0 0 ) ”
  &&  emp
).

Definition stereo_render_entail_wit_8_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z)  (PreH1 : (j >= n)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : (6 <= height)) (PreH15 : (height <= 401)) (PreH16 : (SceneHeight hs m n (m * n ) height )) (PreH17 : (((@Zlength Z) (out)) = (width * height ))) (PreH18 : (SceneCanvasSized hs out (width * height ) m n i j 0 )),
  (SceneCanvasSized hs out ((((4 * n ) + (2 * m ) ) + 1 ) * height ) m n (i + 1 ) 0 0 )
.

Definition stereo_render_return_wit_1 :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SceneCanvasSized hs out (width * height ) m n i 0 0 )),
  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (height = height) ”
  &&  “ (StereogramSized hs out_2 m n height ) ”
  &&  “ (((@Zlength Z) (out_2)) = ((((4 * n ) + (2 * m ) ) + 1 ) * height )) ”
  &&  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) out_2 )
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i >= m)) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (out)) = (width * height ))) (PreH16 : (SceneCanvasSized hs out (width * height ) m n i 0 0 )),
  (IntArray.full canvas (width * height ) out )
|--
  EX (out_2: (@list Z)) ,
  “ (StereogramSized hs out_2 m n height ) ”
  &&  “ (((@Zlength Z) (out_2)) = ((((4 * n ) + (2 * m ) ) + 1 ) * height )) ”
  &&  (IntArray.full canvas ((((4 * n ) + (2 * m ) ) + 1 ) * height ) out_2 )
).

Definition stereo_render_partial_solve_wit_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (done: (@list Z)) (width: Z) (i: Z)  (PreH1 : (i < (width * height ))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i <= (width * height ))) (PreH12 : (6 <= height)) (PreH13 : (height <= 401)) (PreH14 : (SceneHeight hs m n (m * n ) height )) (PreH15 : (((@Zlength Z) (done)) = i)) (PreH16 : forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46))),
  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
  **  (IntArray.undef_seg canvas i (width * height ) )
|--
  “ (i < (width * height )) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (width * height )) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (done)) = i) ”
  &&  “ forall (q : Z), (((0 <= q) /\ (q < i)) -> (((@Znth Z) (q) (done) (0)) = 46)) ”
  &&  (((canvas + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg canvas (i + 1 ) (width * height ) )
  **  (IntArray2.full heights m n hs )
  **  (IntArray.seg canvas 0 i done )
.

Definition stereo_render_partial_solve_wit_2 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= m)) (PreH2 : (m <= 50)) (PreH3 : (1 <= n)) (PreH4 : (n <= 50)) (PreH5 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH6 : (((@Zlength (@list Z)) (hs)) = m)) (PreH7 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH9 : (0 <= i)) (PreH10 : (i < m)) (PreH11 : (0 <= j)) (PreH12 : (j < n)) (PreH13 : (0 <= z)) (PreH14 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH15 : (6 <= height)) (PreH16 : (height <= 401)) (PreH17 : (SceneHeight hs m n (m * n ) height )) (PreH18 : (((@Zlength Z) (out)) = (width * height ))) (PreH19 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (IntArray2.full heights m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0))) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out (width * height ) m n i j z ) ”
  &&  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  (IntArray.full canvas (width * height ) out )
.

Definition stereo_render_partial_solve_wit_3_pure :=
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((((2 * ((m - 1 ) - i ) ) + (3 * z ) ) + 5 ) < height) ”
) \/
(
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (width <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (height <= INT_MAX)) (PreH8 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH9 : (z >= INT_MIN)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (height >= INT_MIN)) (PreH16 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH17 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH18 : (1 <= m)) (PreH19 : (m <= 50)) (PreH20 : (1 <= n)) (PreH21 : (n <= 50)) (PreH22 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH23 : (((@Zlength (@list Z)) (hs)) = m)) (PreH24 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH26 : (0 <= i)) (PreH27 : (i < m)) (PreH28 : (0 <= j)) (PreH29 : (j < n)) (PreH30 : (0 <= z)) (PreH31 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH32 : (6 <= height)) (PreH33 : (height <= 401)) (PreH34 : (SceneHeight hs m n (m * n ) height )) (PreH35 : (((@Zlength Z) (out)) = (width * height ))) (PreH36 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((((2 * ((m - 1 ) - i ) ) + (3 * z ) ) + 5 ) < height) ”
).

Definition stereo_render_partial_solve_wit_3_pure_split_goal_1 :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z <= INT_MAX)) (PreH2 : (j <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (width <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (height <= INT_MAX)) (PreH8 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) <= INT_MAX)) (PreH9 : (z >= INT_MIN)) (PreH10 : (j >= INT_MIN)) (PreH11 : (i >= INT_MIN)) (PreH12 : (width >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (m >= INT_MIN)) (PreH15 : (height >= INT_MIN)) (PreH16 : (((@Znth Z) (j) ((Znth i hs inhabitant)) (0)) >= INT_MIN)) (PreH17 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH18 : (1 <= m)) (PreH19 : (m <= 50)) (PreH20 : (1 <= n)) (PreH21 : (n <= 50)) (PreH22 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH23 : (((@Zlength (@list Z)) (hs)) = m)) (PreH24 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH26 : (0 <= i)) (PreH27 : (i < m)) (PreH28 : (0 <= j)) (PreH29 : (j < n)) (PreH30 : (0 <= z)) (PreH31 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH32 : (6 <= height)) (PreH33 : (height <= 401)) (PreH34 : (SceneHeight hs m n (m * n ) height )) (PreH35 : (((@Zlength Z) (out)) = (width * height ))) (PreH36 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  ((( &( "height" ) )) # Int  |-> height)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "canvas" ) )) # Ptr  |-> canvas)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "z" ) )) # Int  |-> z)
  **  (IntArray.full canvas (width * height ) out )
|--
  “ ((((2 * ((m - 1 ) - i ) ) + (3 * z ) ) + 5 ) < height) ”
.

Definition stereo_render_partial_solve_wit_3_aux :=
forall (hs: (@list (@list Z))) (m: Z) (n: Z) (heights: Z) (height: Z) (canvas: Z) (out: (@list Z)) (width: Z) (i: Z) (j: Z) (z: Z)  `(Inhabited (@list Z)) (PreH1 : (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))) (PreH2 : (1 <= m)) (PreH3 : (m <= 50)) (PreH4 : (1 <= n)) (PreH5 : (n <= 50)) (PreH6 : (width = (((4 * n ) + (2 * m ) ) + 1 ))) (PreH7 : (((@Zlength (@list Z)) (hs)) = m)) (PreH8 : forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n))) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100)))) (PreH10 : (0 <= i)) (PreH11 : (i < m)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= z)) (PreH15 : (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0)))) (PreH16 : (6 <= height)) (PreH17 : (height <= 401)) (PreH18 : (SceneHeight hs m n (m * n ) height )) (PreH19 : (((@Zlength Z) (out)) = (width * height ))) (PreH20 : (SceneCanvasSized hs out (width * height ) m n i j z )),
  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
  **  (IntArray.full canvas (width * height ) out )
|--
  “ (7 <= width) ”
  &&  “ (width <= 301) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (0 <= ((2 * ((m - 1 ) - i ) ) + (4 * j ) )) ”
  &&  “ ((((2 * ((m - 1 ) - i ) ) + (4 * j ) ) + 6 ) < width) ”
  &&  “ (0 <= ((2 * ((m - 1 ) - i ) ) + (3 * z ) )) ”
  &&  “ ((((2 * ((m - 1 ) - i ) ) + (3 * z ) ) + 5 ) < height) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (z < ((@Znth Z) (j) ((Znth i hs inhabitant)) (0))) ”
  &&  “ (1 <= m) ”
  &&  “ (m <= 50) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 50) ”
  &&  “ (width = (((4 * n ) + (2 * m ) ) + 1 )) ”
  &&  “ (((@Zlength (@list Z)) (hs)) = m) ”
  &&  “ forall (r : Z), (((0 <= r) /\ (r < m)) -> (((@Zlength Z) (((@Znth (@list Z)) (r) (hs) ((@nil Z))))) = n)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < m)) /\ (0 <= c)) /\ (c < n)) -> ((1 <= ((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0))) /\ (((@Znth Z) (c) (((@Znth (@list Z)) (r) (hs) ((@nil Z)))) (0)) <= 100))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= z) ”
  &&  “ (z <= ((@Znth Z) (j) (((@Znth (@list Z)) (i) (hs) ((@nil Z)))) (0))) ”
  &&  “ (6 <= height) ”
  &&  “ (height <= 401) ”
  &&  “ (SceneHeight hs m n (m * n ) height ) ”
  &&  “ (((@Zlength Z) (out)) = (width * height )) ”
  &&  “ (SceneCanvasSized hs out (width * height ) m n i j z ) ”
  &&  (IntArray.full canvas (width * height ) out )
  **  (((heights + (((i * n ) + j ) * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i hs inhabitant)) (0)))
  **  (IntArray.missing_i (heights + ((i * n ) * sizeof(INT))) j 0 n (Znth i hs inhabitant) )
  **  (IntArray2.missing_i heights i 0 m n hs )
.

Definition stereo_render_partial_solve_wit_3 := stereo_render_partial_solve_wit_3_pure -> stereo_render_partial_solve_wit_3_aux.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_cube_pixel_safety_wit_1 : cube_pixel_safety_wit_1.
Axiom proof_of_cube_pixel_safety_wit_2 : cube_pixel_safety_wit_2.
Axiom proof_of_cube_pixel_safety_wit_3 : cube_pixel_safety_wit_3.
Axiom proof_of_cube_pixel_safety_wit_4 : cube_pixel_safety_wit_4.
Axiom proof_of_cube_pixel_safety_wit_5 : cube_pixel_safety_wit_5.
Axiom proof_of_cube_pixel_safety_wit_6 : cube_pixel_safety_wit_6.
Axiom proof_of_cube_pixel_safety_wit_7 : cube_pixel_safety_wit_7.
Axiom proof_of_cube_pixel_safety_wit_8 : cube_pixel_safety_wit_8.
Axiom proof_of_cube_pixel_safety_wit_9 : cube_pixel_safety_wit_9.
Axiom proof_of_cube_pixel_safety_wit_10 : cube_pixel_safety_wit_10.
Axiom proof_of_cube_pixel_safety_wit_11 : cube_pixel_safety_wit_11.
Axiom proof_of_cube_pixel_safety_wit_12 : cube_pixel_safety_wit_12.
Axiom proof_of_cube_pixel_safety_wit_13 : cube_pixel_safety_wit_13.
Axiom proof_of_cube_pixel_safety_wit_14 : cube_pixel_safety_wit_14.
Axiom proof_of_cube_pixel_safety_wit_15 : cube_pixel_safety_wit_15.
Axiom proof_of_cube_pixel_safety_wit_16 : cube_pixel_safety_wit_16.
Axiom proof_of_cube_pixel_safety_wit_17 : cube_pixel_safety_wit_17.
Axiom proof_of_cube_pixel_safety_wit_18 : cube_pixel_safety_wit_18.
Axiom proof_of_cube_pixel_safety_wit_19 : cube_pixel_safety_wit_19.
Axiom proof_of_cube_pixel_safety_wit_20 : cube_pixel_safety_wit_20.
Axiom proof_of_cube_pixel_safety_wit_21 : cube_pixel_safety_wit_21.
Axiom proof_of_cube_pixel_safety_wit_22 : cube_pixel_safety_wit_22.
Axiom proof_of_cube_pixel_safety_wit_23 : cube_pixel_safety_wit_23.
Axiom proof_of_cube_pixel_safety_wit_24 : cube_pixel_safety_wit_24.
Axiom proof_of_cube_pixel_safety_wit_25 : cube_pixel_safety_wit_25.
Axiom proof_of_cube_pixel_safety_wit_26 : cube_pixel_safety_wit_26.
Axiom proof_of_cube_pixel_safety_wit_27 : cube_pixel_safety_wit_27.
Axiom proof_of_cube_pixel_safety_wit_28 : cube_pixel_safety_wit_28.
Axiom proof_of_cube_pixel_safety_wit_29 : cube_pixel_safety_wit_29.
Axiom proof_of_cube_pixel_safety_wit_30 : cube_pixel_safety_wit_30.
Axiom proof_of_cube_pixel_safety_wit_31 : cube_pixel_safety_wit_31.
Axiom proof_of_cube_pixel_safety_wit_32 : cube_pixel_safety_wit_32.
Axiom proof_of_cube_pixel_safety_wit_33 : cube_pixel_safety_wit_33.
Axiom proof_of_cube_pixel_safety_wit_34 : cube_pixel_safety_wit_34.
Axiom proof_of_cube_pixel_safety_wit_35 : cube_pixel_safety_wit_35.
Axiom proof_of_cube_pixel_safety_wit_36 : cube_pixel_safety_wit_36.
Axiom proof_of_cube_pixel_safety_wit_37 : cube_pixel_safety_wit_37.
Axiom proof_of_cube_pixel_safety_wit_38 : cube_pixel_safety_wit_38.
Axiom proof_of_cube_pixel_safety_wit_39 : cube_pixel_safety_wit_39.
Axiom proof_of_cube_pixel_safety_wit_40 : cube_pixel_safety_wit_40.
Axiom proof_of_cube_pixel_safety_wit_41 : cube_pixel_safety_wit_41.
Axiom proof_of_cube_pixel_safety_wit_42 : cube_pixel_safety_wit_42.
Axiom proof_of_cube_pixel_safety_wit_43 : cube_pixel_safety_wit_43.
Axiom proof_of_cube_pixel_safety_wit_44 : cube_pixel_safety_wit_44.
Axiom proof_of_cube_pixel_safety_wit_45 : cube_pixel_safety_wit_45.
Axiom proof_of_cube_pixel_safety_wit_46 : cube_pixel_safety_wit_46.
Axiom proof_of_cube_pixel_safety_wit_47 : cube_pixel_safety_wit_47.
Axiom proof_of_cube_pixel_safety_wit_48 : cube_pixel_safety_wit_48.
Axiom proof_of_cube_pixel_safety_wit_49 : cube_pixel_safety_wit_49.
Axiom proof_of_cube_pixel_safety_wit_50 : cube_pixel_safety_wit_50.
Axiom proof_of_cube_pixel_safety_wit_51 : cube_pixel_safety_wit_51.
Axiom proof_of_cube_pixel_safety_wit_52 : cube_pixel_safety_wit_52.
Axiom proof_of_cube_pixel_safety_wit_53 : cube_pixel_safety_wit_53.
Axiom proof_of_cube_pixel_return_wit_1 : cube_pixel_return_wit_1.
Axiom proof_of_cube_pixel_return_wit_2 : cube_pixel_return_wit_2.
Axiom proof_of_cube_pixel_return_wit_3 : cube_pixel_return_wit_3.
Axiom proof_of_cube_pixel_return_wit_4 : cube_pixel_return_wit_4.
Axiom proof_of_cube_pixel_return_wit_5 : cube_pixel_return_wit_5.
Axiom proof_of_cube_pixel_return_wit_6 : cube_pixel_return_wit_6.
Axiom proof_of_cube_pixel_return_wit_7 : cube_pixel_return_wit_7.
Axiom proof_of_cube_pixel_return_wit_8 : cube_pixel_return_wit_8.
Axiom proof_of_cube_pixel_return_wit_9 : cube_pixel_return_wit_9.
Axiom proof_of_cube_pixel_return_wit_10 : cube_pixel_return_wit_10.
Axiom proof_of_cube_pixel_return_wit_11 : cube_pixel_return_wit_11.
Axiom proof_of_cube_pixel_return_wit_12 : cube_pixel_return_wit_12.
Axiom proof_of_cube_pixel_return_wit_13 : cube_pixel_return_wit_13.
Axiom proof_of_cube_pixel_return_wit_14 : cube_pixel_return_wit_14.
Axiom proof_of_cube_pixel_return_wit_15 : cube_pixel_return_wit_15.
Axiom proof_of_cube_pixel_return_wit_16 : cube_pixel_return_wit_16.
Axiom proof_of_cube_pixel_return_wit_17 : cube_pixel_return_wit_17.
Axiom proof_of_cube_pixel_return_wit_18 : cube_pixel_return_wit_18.
Axiom proof_of_cube_pixel_return_wit_19 : cube_pixel_return_wit_19.
Axiom proof_of_cube_pixel_return_wit_20 : cube_pixel_return_wit_20.
Axiom proof_of_cube_pixel_return_wit_21 : cube_pixel_return_wit_21.
Axiom proof_of_cube_pixel_return_wit_22 : cube_pixel_return_wit_22.
Axiom proof_of_cube_pixel_return_wit_23 : cube_pixel_return_wit_23.
Axiom proof_of_cube_pixel_return_wit_24 : cube_pixel_return_wit_24.
Axiom proof_of_cube_pixel_return_wit_25 : cube_pixel_return_wit_25.
Axiom proof_of_cube_pixel_return_wit_26 : cube_pixel_return_wit_26.
Axiom proof_of_cube_pixel_return_wit_27 : cube_pixel_return_wit_27.
Axiom proof_of_stereo_cube_safety_wit_1 : stereo_cube_safety_wit_1.
Axiom proof_of_stereo_cube_safety_wit_2 : stereo_cube_safety_wit_2.
Axiom proof_of_stereo_cube_safety_wit_3 : stereo_cube_safety_wit_3.
Axiom proof_of_stereo_cube_safety_wit_4 : stereo_cube_safety_wit_4.
Axiom proof_of_stereo_cube_safety_wit_5 : stereo_cube_safety_wit_5.
Axiom proof_of_stereo_cube_safety_wit_6 : stereo_cube_safety_wit_6.
Axiom proof_of_stereo_cube_safety_wit_7 : stereo_cube_safety_wit_7.
Axiom proof_of_stereo_cube_safety_wit_8 : stereo_cube_safety_wit_8.
Axiom proof_of_stereo_cube_safety_wit_9 : stereo_cube_safety_wit_9.
Axiom proof_of_stereo_cube_safety_wit_10 : stereo_cube_safety_wit_10.
Axiom proof_of_stereo_cube_safety_wit_11 : stereo_cube_safety_wit_11.
Axiom proof_of_stereo_cube_safety_wit_12 : stereo_cube_safety_wit_12.
Axiom proof_of_stereo_cube_safety_wit_13 : stereo_cube_safety_wit_13.
Axiom proof_of_stereo_cube_safety_wit_14 : stereo_cube_safety_wit_14.
Axiom proof_of_stereo_cube_safety_wit_15 : stereo_cube_safety_wit_15.
Axiom proof_of_stereo_cube_entail_wit_1 : stereo_cube_entail_wit_1.
Axiom proof_of_stereo_cube_entail_wit_2 : stereo_cube_entail_wit_2.
Axiom proof_of_stereo_cube_entail_wit_3 : stereo_cube_entail_wit_3.
Axiom proof_of_stereo_cube_entail_wit_4_1 : stereo_cube_entail_wit_4_1.
Axiom proof_of_stereo_cube_entail_wit_4_2 : stereo_cube_entail_wit_4_2.
Axiom proof_of_stereo_cube_entail_wit_5 : stereo_cube_entail_wit_5.
Axiom proof_of_stereo_cube_return_wit_1 : stereo_cube_return_wit_1.
Axiom proof_of_stereo_cube_partial_solve_wit_1 : stereo_cube_partial_solve_wit_1.
Axiom proof_of_stereo_cube_partial_solve_wit_2 : stereo_cube_partial_solve_wit_2.
Axiom proof_of_stereo_height_safety_wit_1 : stereo_height_safety_wit_1.
Axiom proof_of_stereo_height_safety_wit_2 : stereo_height_safety_wit_2.
Axiom proof_of_stereo_height_safety_wit_3 : stereo_height_safety_wit_3.
Axiom proof_of_stereo_height_safety_wit_4 : stereo_height_safety_wit_4.
Axiom proof_of_stereo_height_safety_wit_5 : stereo_height_safety_wit_5.
Axiom proof_of_stereo_height_safety_wit_6 : stereo_height_safety_wit_6.
Axiom proof_of_stereo_height_safety_wit_7 : stereo_height_safety_wit_7.
Axiom proof_of_stereo_height_safety_wit_8 : stereo_height_safety_wit_8.
Axiom proof_of_stereo_height_safety_wit_9 : stereo_height_safety_wit_9.
Axiom proof_of_stereo_height_safety_wit_10 : stereo_height_safety_wit_10.
Axiom proof_of_stereo_height_safety_wit_11 : stereo_height_safety_wit_11.
Axiom proof_of_stereo_height_safety_wit_12 : stereo_height_safety_wit_12.
Axiom proof_of_stereo_height_safety_wit_13 : stereo_height_safety_wit_13.
Axiom proof_of_stereo_height_safety_wit_14 : stereo_height_safety_wit_14.
Axiom proof_of_stereo_height_safety_wit_15 : stereo_height_safety_wit_15.
Axiom proof_of_stereo_height_safety_wit_16 : stereo_height_safety_wit_16.
Axiom proof_of_stereo_height_safety_wit_17 : stereo_height_safety_wit_17.
Axiom proof_of_stereo_height_safety_wit_18 : stereo_height_safety_wit_18.
Axiom proof_of_stereo_height_safety_wit_19 : stereo_height_safety_wit_19.
Axiom proof_of_stereo_height_safety_wit_20 : stereo_height_safety_wit_20.
Axiom proof_of_stereo_height_safety_wit_21 : stereo_height_safety_wit_21.
Axiom proof_of_stereo_height_entail_wit_1 : stereo_height_entail_wit_1.
Axiom proof_of_stereo_height_entail_wit_2 : stereo_height_entail_wit_2.
Axiom proof_of_stereo_height_entail_wit_3_1 : stereo_height_entail_wit_3_1.
Axiom proof_of_stereo_height_entail_wit_3_2 : stereo_height_entail_wit_3_2.
Axiom proof_of_stereo_height_entail_wit_4 : stereo_height_entail_wit_4.
Axiom proof_of_stereo_height_return_wit_1 : stereo_height_return_wit_1.
Axiom proof_of_stereo_height_partial_solve_wit_1 : stereo_height_partial_solve_wit_1.
Axiom proof_of_stereo_render_safety_wit_1 : stereo_render_safety_wit_1.
Axiom proof_of_stereo_render_safety_wit_2 : stereo_render_safety_wit_2.
Axiom proof_of_stereo_render_safety_wit_3 : stereo_render_safety_wit_3.
Axiom proof_of_stereo_render_safety_wit_4 : stereo_render_safety_wit_4.
Axiom proof_of_stereo_render_safety_wit_5 : stereo_render_safety_wit_5.
Axiom proof_of_stereo_render_safety_wit_6 : stereo_render_safety_wit_6.
Axiom proof_of_stereo_render_safety_wit_7 : stereo_render_safety_wit_7.
Axiom proof_of_stereo_render_safety_wit_8 : stereo_render_safety_wit_8.
Axiom proof_of_stereo_render_safety_wit_9 : stereo_render_safety_wit_9.
Axiom proof_of_stereo_render_safety_wit_10 : stereo_render_safety_wit_10.
Axiom proof_of_stereo_render_safety_wit_11 : stereo_render_safety_wit_11.
Axiom proof_of_stereo_render_safety_wit_12 : stereo_render_safety_wit_12.
Axiom proof_of_stereo_render_safety_wit_13 : stereo_render_safety_wit_13.
Axiom proof_of_stereo_render_safety_wit_14 : stereo_render_safety_wit_14.
Axiom proof_of_stereo_render_safety_wit_15 : stereo_render_safety_wit_15.
Axiom proof_of_stereo_render_safety_wit_16 : stereo_render_safety_wit_16.
Axiom proof_of_stereo_render_safety_wit_17 : stereo_render_safety_wit_17.
Axiom proof_of_stereo_render_safety_wit_18 : stereo_render_safety_wit_18.
Axiom proof_of_stereo_render_safety_wit_19 : stereo_render_safety_wit_19.
Axiom proof_of_stereo_render_safety_wit_20 : stereo_render_safety_wit_20.
Axiom proof_of_stereo_render_safety_wit_21 : stereo_render_safety_wit_21.
Axiom proof_of_stereo_render_safety_wit_22 : stereo_render_safety_wit_22.
Axiom proof_of_stereo_render_safety_wit_23 : stereo_render_safety_wit_23.
Axiom proof_of_stereo_render_safety_wit_24 : stereo_render_safety_wit_24.
Axiom proof_of_stereo_render_safety_wit_25 : stereo_render_safety_wit_25.
Axiom proof_of_stereo_render_safety_wit_26 : stereo_render_safety_wit_26.
Axiom proof_of_stereo_render_safety_wit_27 : stereo_render_safety_wit_27.
Axiom proof_of_stereo_render_safety_wit_28 : stereo_render_safety_wit_28.
Axiom proof_of_stereo_render_safety_wit_29 : stereo_render_safety_wit_29.
Axiom proof_of_stereo_render_safety_wit_30 : stereo_render_safety_wit_30.
Axiom proof_of_stereo_render_safety_wit_31 : stereo_render_safety_wit_31.
Axiom proof_of_stereo_render_safety_wit_32 : stereo_render_safety_wit_32.
Axiom proof_of_stereo_render_safety_wit_33 : stereo_render_safety_wit_33.
Axiom proof_of_stereo_render_safety_wit_34 : stereo_render_safety_wit_34.
Axiom proof_of_stereo_render_safety_wit_35 : stereo_render_safety_wit_35.
Axiom proof_of_stereo_render_safety_wit_36 : stereo_render_safety_wit_36.
Axiom proof_of_stereo_render_safety_wit_37 : stereo_render_safety_wit_37.
Axiom proof_of_stereo_render_safety_wit_38 : stereo_render_safety_wit_38.
Axiom proof_of_stereo_render_safety_wit_39 : stereo_render_safety_wit_39.
Axiom proof_of_stereo_render_entail_wit_1 : stereo_render_entail_wit_1.
Axiom proof_of_stereo_render_entail_wit_2 : stereo_render_entail_wit_2.
Axiom proof_of_stereo_render_entail_wit_3 : stereo_render_entail_wit_3.
Axiom proof_of_stereo_render_entail_wit_4 : stereo_render_entail_wit_4.
Axiom proof_of_stereo_render_entail_wit_5 : stereo_render_entail_wit_5.
Axiom proof_of_stereo_render_entail_wit_6 : stereo_render_entail_wit_6.
Axiom proof_of_stereo_render_entail_wit_7 : stereo_render_entail_wit_7.
Axiom proof_of_stereo_render_entail_wit_8 : stereo_render_entail_wit_8.
Axiom proof_of_stereo_render_return_wit_1 : stereo_render_return_wit_1.
Axiom proof_of_stereo_render_partial_solve_wit_1 : stereo_render_partial_solve_wit_1.
Axiom proof_of_stereo_render_partial_solve_wit_2 : stereo_render_partial_solve_wit_2.
Axiom proof_of_stereo_render_partial_solve_wit_3_pure : stereo_render_partial_solve_wit_3_pure.
Axiom proof_of_stereo_render_partial_solve_wit_3 : stereo_render_partial_solve_wit_3.

End VC_Correct.
