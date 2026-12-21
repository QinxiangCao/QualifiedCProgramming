From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Import rps_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1328 Require Import rps_c_program_spec.
Import rps_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1328.rps_lib.
Local Open Scope sac_scope.

(*----- Function rps_win -----*)

Definition rps_win_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (0 <= x)) (PreH2 : (x <= 4)) (PreH3 : (0 <= y)) (PreH4 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 4)) (PreH4 : (0 <= y)) (PreH5 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition rps_win_safety_wit_3 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 2)) (PreH2 : (x = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_4 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 2)) (PreH3 : (x = 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_5 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_6 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 0)) (PreH2 : (0 <= x)) (PreH3 : (x <= 4)) (PreH4 : (0 <= y)) (PreH5 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_7 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 3)) (PreH2 : (y <> 2)) (PreH3 : (x = 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_8 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 1)) (PreH2 : (y <> 3)) (PreH3 : (y <> 2)) (PreH4 : (x = 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_9 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 1)) (PreH2 : (x <> 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_10 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_11 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 0)) (PreH3 : (x = 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_12 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_13 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 1)) (PreH2 : (y <> 3)) (PreH3 : (y <> 2)) (PreH4 : (x = 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition rps_win_safety_wit_14 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 1)) (PreH2 : (x <> 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition rps_win_safety_wit_15 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 3)) (PreH2 : (y <> 0)) (PreH3 : (x = 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition rps_win_safety_wit_16 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 2)) (PreH2 : (x <> 1)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (x = 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_17 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 2)) (PreH2 : (y <> 3)) (PreH3 : (y <> 0)) (PreH4 : (x = 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_18 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 2)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_19 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 1)) (PreH2 : (x = 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_20 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 1)) (PreH3 : (x = 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_21 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (x = 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_22 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 2)) (PreH2 : (y <> 3)) (PreH3 : (y <> 0)) (PreH4 : (x = 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_23 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 2)) (PreH2 : (x <> 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_24 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 2)) (PreH2 : (x <> 1)) (PreH3 : (y <> 3)) (PreH4 : (y <> 2)) (PreH5 : (x = 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_25 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 4)) (PreH2 : (y <> 1)) (PreH3 : (x = 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (3 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 3) ”
.

Definition rps_win_safety_wit_26 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 3)) (PreH2 : (x <> 2)) (PreH3 : (y <> 3)) (PreH4 : (y <> 0)) (PreH5 : (x = 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_27 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 3)) (PreH2 : (x <> 2)) (PreH3 : (x <> 1)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (x = 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_28 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 3)) (PreH2 : (y <> 4)) (PreH3 : (y <> 1)) (PreH4 : (x = 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_29 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 3)) (PreH2 : (x <> 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition rps_win_safety_wit_30 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 2)) (PreH2 : (x = 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_31 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 2)) (PreH3 : (x = 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_32 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_33 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 3)) (PreH2 : (y <> 4)) (PreH3 : (y <> 1)) (PreH4 : (x = 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_34 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 3)) (PreH2 : (x <> 2)) (PreH3 : (x <> 1)) (PreH4 : (y <> 3)) (PreH5 : (y <> 2)) (PreH6 : (x = 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_35 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 3)) (PreH2 : (x <> 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_36 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 3)) (PreH2 : (x <> 2)) (PreH3 : (y <> 3)) (PreH4 : (y <> 0)) (PreH5 : (x = 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_37 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 4)) (PreH2 : (y <> 2)) (PreH3 : (x = 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (4 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 4) ”
.

Definition rps_win_safety_wit_38 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 3)) (PreH3 : (y <> 4)) (PreH4 : (y <> 1)) (PreH5 : (x = 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_39 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (x = 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_40 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_41 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (y <> 3)) (PreH5 : (y <> 0)) (PreH6 : (x = 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_42 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 4)) (PreH2 : (y <> 4)) (PreH3 : (y <> 2)) (PreH4 : (x = 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ False ”
.

Definition rps_win_safety_wit_43 :=
forall (x: Z) (y: Z)  (PreH1 : (x = 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_44 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 0)) (PreH2 : (x = 4)) (PreH3 : (x <> 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_45 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_46 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 4)) (PreH3 : (x <> 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_win_safety_wit_47 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (y <> 4)) (PreH3 : (y <> 2)) (PreH4 : (x = 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_48 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (y <> 3)) (PreH5 : (y <> 0)) (PreH6 : (x = 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_49 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (x = 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_50 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (y <> 4)) (PreH4 : (y <> 1)) (PreH5 : (x = 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_safety_wit_51 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_win_return_wit_1 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (y <> 4)) (PreH3 : (y <> 2)) (PreH4 : (x = 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (y <> 4)) (PreH3 : (y <> 2)) (PreH4 : (x = 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (3) (y))) ”
  &&  emp
).

Definition rps_win_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (y <> 4)) (PreH3 : (y <> 2)) (PreH4 : (x = 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (0 = (RPSPoint (3) (y)))
.

Definition rps_win_return_wit_2 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (y <> 3)) (PreH5 : (y <> 0)) (PreH6 : (x = 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (y <> 3)) (PreH5 : (y <> 0)) (PreH6 : (x = 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (1) (y))) ”
  &&  emp
).

Definition rps_win_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (y <> 3)) (PreH5 : (y <> 0)) (PreH6 : (x = 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (0 = (RPSPoint (1) (y)))
.

Definition rps_win_return_wit_3 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (x = 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (x = 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (0) (y))) ”
  &&  emp
).

Definition rps_win_return_wit_3_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (y <> 3)) (PreH6 : (y <> 2)) (PreH7 : (x = 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (0 = (RPSPoint (0) (y)))
.

Definition rps_win_return_wit_4 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (y <> 4)) (PreH4 : (y <> 1)) (PreH5 : (x = 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (y <> 4)) (PreH4 : (y <> 1)) (PreH5 : (x = 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (2) (y))) ”
  &&  emp
).

Definition rps_win_return_wit_4_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <> 4)) (PreH2 : (x <> 3)) (PreH3 : (y <> 4)) (PreH4 : (y <> 1)) (PreH5 : (x = 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (0 = (RPSPoint (2) (y)))
.

Definition rps_win_return_wit_5 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y <> 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y <> 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (0 = (RPSPoint (4) (y))) ”
  &&  emp
).

Definition rps_win_return_wit_5_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y <> 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (0 = (RPSPoint (4) (y)))
.

Definition rps_win_return_wit_6 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (4) (1))) ”
  &&  emp
).

Definition rps_win_return_wit_6_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (y <> 0)) (PreH3 : (x = 4)) (PreH4 : (x <> 3)) (PreH5 : (x <> 2)) (PreH6 : (x <> 1)) (PreH7 : (x <> 0)) (PreH8 : (0 <= x)) (PreH9 : (x <= 4)) (PreH10 : (0 <= y)) (PreH11 : (y <= 4)),
  (1 = (RPSPoint (4) (1)))
.

Definition rps_win_return_wit_7 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 4)) (PreH3 : (x <> 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 4)) (PreH3 : (x <> 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (4) (0))) ”
  &&  emp
).

Definition rps_win_return_wit_7_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 4)) (PreH3 : (x <> 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  (1 = (RPSPoint (4) (0)))
.

Definition rps_win_return_wit_8 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 2)) (PreH3 : (x = 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 2)) (PreH3 : (x = 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (3) (4))) ”
  &&  emp
).

Definition rps_win_return_wit_8_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 2)) (PreH3 : (x = 3)) (PreH4 : (x <> 2)) (PreH5 : (x <> 1)) (PreH6 : (x <> 0)) (PreH7 : (0 <= x)) (PreH8 : (x <= 4)) (PreH9 : (0 <= y)) (PreH10 : (y <= 4)),
  (1 = (RPSPoint (3) (4)))
.

Definition rps_win_return_wit_9 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (3) (2))) ”
  &&  emp
).

Definition rps_win_return_wit_9_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 3)) (PreH3 : (x <> 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  (1 = (RPSPoint (3) (2)))
.

Definition rps_win_return_wit_10 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 1)) (PreH3 : (x = 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 1)) (PreH3 : (x = 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (2) (4))) ”
  &&  emp
).

Definition rps_win_return_wit_10_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 4)) (PreH2 : (y <> 1)) (PreH3 : (x = 2)) (PreH4 : (x <> 1)) (PreH5 : (x <> 0)) (PreH6 : (0 <= x)) (PreH7 : (x <= 4)) (PreH8 : (0 <= y)) (PreH9 : (y <= 4)),
  (1 = (RPSPoint (2) (4)))
.

Definition rps_win_return_wit_11 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (x = 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (x = 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (2) (1))) ”
  &&  emp
).

Definition rps_win_return_wit_11_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 1)) (PreH2 : (x = 2)) (PreH3 : (x <> 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  (1 = (RPSPoint (2) (1)))
.

Definition rps_win_return_wit_12 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 0)) (PreH3 : (x = 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 0)) (PreH3 : (x = 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (1) (3))) ”
  &&  emp
).

Definition rps_win_return_wit_12_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 0)) (PreH3 : (x = 1)) (PreH4 : (x <> 0)) (PreH5 : (0 <= x)) (PreH6 : (x <= 4)) (PreH7 : (0 <= y)) (PreH8 : (y <= 4)),
  (1 = (RPSPoint (1) (3)))
.

Definition rps_win_return_wit_13 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (1) (0))) ”
  &&  emp
).

Definition rps_win_return_wit_13_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 0)) (PreH2 : (x = 1)) (PreH3 : (x <> 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  (1 = (RPSPoint (1) (0)))
.

Definition rps_win_return_wit_14 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 2)) (PreH3 : (x = 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 2)) (PreH3 : (x = 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (0) (3))) ”
  &&  emp
).

Definition rps_win_return_wit_14_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 3)) (PreH2 : (y <> 2)) (PreH3 : (x = 0)) (PreH4 : (0 <= x)) (PreH5 : (x <= 4)) (PreH6 : (0 <= y)) (PreH7 : (y <= 4)),
  (1 = (RPSPoint (0) (3)))
.

Definition rps_win_return_wit_15 :=
(
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (x) (y))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  TT && emp 
|--
  “ (1 = (RPSPoint (0) (2))) ”
  &&  emp
).

Definition rps_win_return_wit_15_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (y = 2)) (PreH2 : (x = 0)) (PreH3 : (0 <= x)) (PreH4 : (x <= 4)) (PreH5 : (0 <= y)) (PreH6 : (y <= 4)),
  (1 = (RPSPoint (0) (2)))
.

(*----- Function rps -----*)

Definition rps_safety_wit_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z)  (PreH1 : (RPSPre n la lb )),
  ((( &( "score_a" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_safety_wit_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z)  (PreH1 : (RPSPre n la lb )),
  ((( &( "score_b" ) )) # Int  |->_)
  **  ((( &( "score_a" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_safety_wit_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z)  (PreH1 : (RPSPre n la lb )),
  ((( &( "t" ) )) # Int  |->_)
  **  ((( &( "score_b" ) )) # Int  |-> 0)
  **  ((( &( "score_a" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition rps_safety_wit_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  ((( &( "x" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((t <> (INT_MIN)) \/ (na <> (-1))) ”
  &&  “ (na <> 0) ”
.

Definition rps_safety_wit_5 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  ((( &( "y" ) )) # Int  |->_)
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((t <> (INT_MIN)) \/ (nb <> (-1))) ”
  &&  “ (nb <> 0) ”
.

Definition rps_safety_wit_6 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : (t < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200)) (PreH10 : (1 <= na)) (PreH11 : (na <= 200)) (PreH12 : (1 <= nb)) (PreH13 : (nb <= 200)) (PreH14 : (0 <= t)) (PreH15 : (t <= n)) (PreH16 : (0 <= (t % ( na ) ))) (PreH17 : ((t % ( na ) ) < na)) (PreH18 : (0 <= (t % ( nb ) ))) (PreH19 : ((t % ( nb ) ) < nb)) (PreH20 : (0 <= score_a)) (PreH21 : (score_a <= t)) (PreH22 : (0 <= score_b)) (PreH23 : (score_b <= t)) (PreH24 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH25 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH26 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |-> retval_2)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((score_a + retval ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score_a + retval )) ”
.

Definition rps_safety_wit_7 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : (t < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200)) (PreH10 : (1 <= na)) (PreH11 : (na <= 200)) (PreH12 : (1 <= nb)) (PreH13 : (nb <= 200)) (PreH14 : (0 <= t)) (PreH15 : (t <= n)) (PreH16 : (0 <= (t % ( na ) ))) (PreH17 : ((t % ( na ) ) < na)) (PreH18 : (0 <= (t % ( nb ) ))) (PreH19 : ((t % ( nb ) ) < nb)) (PreH20 : (0 <= score_a)) (PreH21 : (score_a <= t)) (PreH22 : (0 <= score_b)) (PreH23 : (score_b <= t)) (PreH24 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH25 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH26 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |-> retval_2)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> (score_a + retval ))
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((score_b + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (score_b + retval_2 )) ”
.

Definition rps_safety_wit_8 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : (t < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200)) (PreH10 : (1 <= na)) (PreH11 : (na <= 200)) (PreH12 : (1 <= nb)) (PreH13 : (nb <= 200)) (PreH14 : (0 <= t)) (PreH15 : (t <= n)) (PreH16 : (0 <= (t % ( na ) ))) (PreH17 : ((t % ( na ) ) < na)) (PreH18 : (0 <= (t % ( nb ) ))) (PreH19 : ((t % ( nb ) ) < nb)) (PreH20 : (0 <= score_a)) (PreH21 : (score_a <= t)) (PreH22 : (0 <= score_b)) (PreH23 : (score_b <= t)) (PreH24 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH25 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH26 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |-> retval_2)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> (score_a + retval ))
  **  ((( &( "score_b" ) )) # Int  |-> (score_b + retval_2 ))
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((t + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (t + 1 )) ”
.

Definition rps_safety_wit_9 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : (t < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200)) (PreH10 : (1 <= na)) (PreH11 : (na <= 200)) (PreH12 : (1 <= nb)) (PreH13 : (nb <= 200)) (PreH14 : (0 <= t)) (PreH15 : (t <= n)) (PreH16 : (0 <= (t % ( na ) ))) (PreH17 : ((t % ( na ) ) < na)) (PreH18 : (0 <= (t % ( nb ) ))) (PreH19 : ((t % ( nb ) ) < nb)) (PreH20 : (0 <= score_a)) (PreH21 : (score_a <= t)) (PreH22 : (0 <= score_b)) (PreH23 : (score_b <= t)) (PreH24 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH25 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH26 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |-> retval_2)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> (score_a + retval ))
  **  ((( &( "score_b" ) )) # Int  |-> (score_b + retval_2 ))
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition rps_entail_wit_1 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z)  (PreH1 : (RPSPre n la lb )),
  ((( &( "t" ) )) # Int  |-> 0)
  **  ((( &( "score_b" ) )) # Int  |-> 0)
  **  ((( &( "score_a" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  EX (t: Z)  (score_a: Z)  (score_b: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= n) ”
  &&  “ (0 <= (t % ( na ) )) ”
  &&  “ ((t % ( na ) ) < na) ”
  &&  “ (0 <= (t % ( nb ) )) ”
  &&  “ ((t % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a) ”
  &&  “ (score_a <= t) ”
  &&  “ (0 <= score_b) ”
  &&  “ (score_b <= t) ”
  &&  “ (score_a = (PeriodicScore (t) (la) (lb))) ”
  &&  “ (score_b = (PeriodicScore (t) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  TT && emp 
|--
  “ ((PeriodicScore (0) (lb) (la)) <= 0) ”
  &&  “ (0 <= (PeriodicScore (0) (lb) (la))) ”
  &&  “ ((PeriodicScore (0) (la) (lb)) <= 0) ”
  &&  “ (0 <= (PeriodicScore (0) (la) (lb))) ”
  &&  “ ((0 % ( nb ) ) < nb) ”
  &&  “ (0 <= (0 % ( nb ) )) ”
  &&  “ ((0 % ( na ) ) < na) ”
  &&  “ (0 <= (0 % ( na ) )) ”
  &&  “ (0 <= n) ”
  &&  “ (nb <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= n) ”
  &&  “ (0 = (PeriodicScore (0) (lb) (la))) ”
  &&  “ (0 = (PeriodicScore (0) (la) (lb))) ”
  &&  “ (0 = (PeriodicScore (0) (la) (lb))) ”
  &&  “ (0 = (PeriodicScore (0) (lb) (la))) ”
  &&  “ (0 = (PeriodicScore (0) (lb) (la))) ”
  &&  “ (0 = (PeriodicScore (0) (la) (lb))) ”
  &&  emp
).

Definition rps_entail_wit_1_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  ((PeriodicScore (0) (lb) (la)) <= 0)
.

Definition rps_entail_wit_1_split_goal_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 <= (PeriodicScore (0) (lb) (la)))
.

Definition rps_entail_wit_1_split_goal_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  ((PeriodicScore (0) (la) (lb)) <= 0)
.

Definition rps_entail_wit_1_split_goal_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 <= (PeriodicScore (0) (la) (lb)))
.

Definition rps_entail_wit_1_split_goal_5 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  ((0 % ( nb ) ) < nb)
.

Definition rps_entail_wit_1_split_goal_6 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 <= (0 % ( nb ) ))
.

Definition rps_entail_wit_1_split_goal_7 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  ((0 % ( na ) ) < na)
.

Definition rps_entail_wit_1_split_goal_8 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 <= (0 % ( na ) ))
.

Definition rps_entail_wit_1_split_goal_9 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 <= n)
.

Definition rps_entail_wit_1_split_goal_10 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (nb <= 200)
.

Definition rps_entail_wit_1_split_goal_11 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (1 <= nb)
.

Definition rps_entail_wit_1_split_goal_12 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (na <= 200)
.

Definition rps_entail_wit_1_split_goal_13 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (1 <= na)
.

Definition rps_entail_wit_1_split_goal_14 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (n <= 200)
.

Definition rps_entail_wit_1_split_goal_15 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (1 <= n)
.

Definition rps_entail_wit_1_split_goal_16 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (lb) (la)))
.

Definition rps_entail_wit_1_split_goal_17 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (la) (lb)))
.

Definition rps_entail_wit_1_split_goal_18 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (la) (lb)))
.

Definition rps_entail_wit_1_split_goal_19 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (lb) (la)))
.

Definition rps_entail_wit_1_split_goal_20 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (lb) (la)))
.

Definition rps_entail_wit_1_split_goal_21 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z)  (PreH1 : (((@Zlength Z) (lb)) = nb)) (PreH2 : (((@Zlength Z) (la)) = na)) (PreH3 : (RPSPre n la lb )),
  (0 = (PeriodicScore (0) (la) (lb)))
.

Definition rps_entail_wit_2 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= 1)) (PreH4 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : (t < n)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200)) (PreH10 : (1 <= na)) (PreH11 : (na <= 200)) (PreH12 : (1 <= nb)) (PreH13 : (nb <= 200)) (PreH14 : (0 <= t)) (PreH15 : (t <= n)) (PreH16 : (0 <= (t % ( na ) ))) (PreH17 : ((t % ( na ) ) < na)) (PreH18 : (0 <= (t % ( nb ) ))) (PreH19 : ((t % ( nb ) ) < nb)) (PreH20 : (0 <= score_a)) (PreH21 : (score_a <= t)) (PreH22 : (0 <= score_b)) (PreH23 : (score_b <= t)) (PreH24 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH25 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH26 : (RPSPre n la lb )),
  (IntArray.full b nb lb )
  **  (IntArray.full a na la )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> (t + 1 ))
  **  ((( &( "score_a" ) )) # Int  |-> (score_a + retval ))
  **  ((( &( "score_b" ) )) # Int  |-> (score_b + retval_2 ))
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  EX (t_2: Z)  (score_a_2: Z)  (score_b_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t_2) ”
  &&  “ (t_2 <= n) ”
  &&  “ (0 <= (t_2 % ( na ) )) ”
  &&  “ ((t_2 % ( na ) ) < na) ”
  &&  “ (0 <= (t_2 % ( nb ) )) ”
  &&  “ ((t_2 % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a_2) ”
  &&  “ (score_a_2 <= t_2) ”
  &&  “ (0 <= score_b_2) ”
  &&  “ (score_b_2 <= t_2) ”
  &&  “ (score_a_2 = (PeriodicScore (t_2) (la) (lb))) ”
  &&  “ (score_b_2 = (PeriodicScore (t_2) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t_2)
  **  ((( &( "score_a" ) )) # Int  |-> score_a_2)
  **  ((( &( "score_b" ) )) # Int  |-> score_b_2)
  **  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  TT && emp 
|--
  “ ((PeriodicScore ((t + 1 )) (lb) (la)) <= (t + 1 )) ”
  &&  “ (0 <= (PeriodicScore ((t + 1 )) (lb) (la))) ”
  &&  “ ((PeriodicScore ((t + 1 )) (la) (lb)) <= (t + 1 )) ”
  &&  “ (0 <= (PeriodicScore ((t + 1 )) (la) (lb))) ”
  &&  “ (((t + 1 ) % ( nb ) ) < nb) ”
  &&  “ (0 <= ((t + 1 ) % ( nb ) )) ”
  &&  “ (((t + 1 ) % ( na ) ) < na) ”
  &&  “ (0 <= ((t + 1 ) % ( na ) )) ”
  &&  “ ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb))) ”
  &&  “ ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la))) ”
  &&  “ ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb))) ”
  &&  “ ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la))) ”
  &&  “ ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb))) ”
  &&  “ ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la))) ”
  &&  emp
).

Definition rps_entail_wit_2_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((PeriodicScore ((t + 1 )) (lb) (la)) <= (t + 1 ))
.

Definition rps_entail_wit_2_split_goal_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (0 <= (PeriodicScore ((t + 1 )) (lb) (la)))
.

Definition rps_entail_wit_2_split_goal_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((PeriodicScore ((t + 1 )) (la) (lb)) <= (t + 1 ))
.

Definition rps_entail_wit_2_split_goal_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (0 <= (PeriodicScore ((t + 1 )) (la) (lb)))
.

Definition rps_entail_wit_2_split_goal_5 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (((t + 1 ) % ( nb ) ) < nb)
.

Definition rps_entail_wit_2_split_goal_6 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (0 <= ((t + 1 ) % ( nb ) ))
.

Definition rps_entail_wit_2_split_goal_7 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (((t + 1 ) % ( na ) ) < na)
.

Definition rps_entail_wit_2_split_goal_8 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  (0 <= ((t + 1 ) % ( na ) ))
.

Definition rps_entail_wit_2_split_goal_9 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb)))
.

Definition rps_entail_wit_2_split_goal_10 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la)))
.

Definition rps_entail_wit_2_split_goal_11 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb)))
.

Definition rps_entail_wit_2_split_goal_12 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la)))
.

Definition rps_entail_wit_2_split_goal_13 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_a + retval ) = (PeriodicScore ((t + 1 )) (la) (lb)))
.

Definition rps_entail_wit_2_split_goal_14 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z) (retval_2: Z)  (PreH1 : (((@Zlength Z) (la)) = na)) (PreH2 : (((@Zlength Z) (lb)) = nb)) (PreH3 : (retval_2 = (RPSPoint ((Znth (t % ( nb ) ) lb 0)) ((Znth (t % ( na ) ) la 0))))) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= 1)) (PreH6 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : (t < n)) (PreH10 : (1 <= n)) (PreH11 : (n <= 200)) (PreH12 : (1 <= na)) (PreH13 : (na <= 200)) (PreH14 : (1 <= nb)) (PreH15 : (nb <= 200)) (PreH16 : (0 <= t)) (PreH17 : (t <= n)) (PreH18 : (0 <= (t % ( na ) ))) (PreH19 : ((t % ( na ) ) < na)) (PreH20 : (0 <= (t % ( nb ) ))) (PreH21 : ((t % ( nb ) ) < nb)) (PreH22 : (0 <= score_a)) (PreH23 : (score_a <= t)) (PreH24 : (0 <= score_b)) (PreH25 : (score_b <= t)) (PreH26 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH27 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH28 : (RPSPre n la lb )),
  ((score_b + retval_2 ) = (PeriodicScore ((t + 1 )) (lb) (la)))
.

Definition rps_return_wit_1 :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |-> score_a)
  **  ((out_b) # Int  |-> score_b)
|--
  EX (sa: Z)  (sb: Z) ,
  “ (RPSSpec n la lb sa sb ) ”
  &&  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |-> sa)
  **  ((out_b) # Int  |-> sb)
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  TT && emp 
|--
  “ (RPSSpec n la lb score_a score_b ) ”
  &&  emp
).

Definition rps_return_wit_1_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (na: Z) (nb: Z) (n: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  (RPSSpec n la lb score_a score_b )
.

Definition rps_partial_solve_wit_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (t < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= n) ”
  &&  “ (0 <= (t % ( na ) )) ”
  &&  “ ((t % ( na ) ) < na) ”
  &&  “ (0 <= (t % ( nb ) )) ”
  &&  “ ((t % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a) ”
  &&  “ (score_a <= t) ”
  &&  “ (0 <= score_b) ”
  &&  “ (score_b <= t) ”
  &&  “ (score_a = (PeriodicScore (t) (la) (lb))) ”
  &&  “ (score_b = (PeriodicScore (t) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  (((a + ((t % ( na ) ) * sizeof(INT)))) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  (IntArray.missing_i a (t % ( na ) ) 0 na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
.

Definition rps_partial_solve_wit_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  (IntArray.full a na la )
  **  (IntArray.full b nb lb )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (t < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= n) ”
  &&  “ (0 <= (t % ( na ) )) ”
  &&  “ ((t % ( na ) ) < na) ”
  &&  “ (0 <= (t % ( nb ) )) ”
  &&  “ ((t % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a) ”
  &&  “ (score_a <= t) ”
  &&  “ (0 <= score_b) ”
  &&  “ (score_b <= t) ”
  &&  “ (score_a = (PeriodicScore (t) (la) (lb))) ”
  &&  “ (score_b = (PeriodicScore (t) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  (((b + ((t % ( nb ) ) * sizeof(INT)))) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.missing_i b (t % ( nb ) ) 0 nb lb )
  **  (IntArray.full a na la )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
.

Definition rps_partial_solve_wit_3_pure :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
  &&  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (score_b >= INT_MIN)) (PreH10 : (score_a >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (nb >= INT_MIN)) (PreH14 : (na >= INT_MIN)) (PreH15 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH16 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH17 : (t < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200)) (PreH20 : (1 <= na)) (PreH21 : (na <= 200)) (PreH22 : (1 <= nb)) (PreH23 : (nb <= 200)) (PreH24 : (0 <= t)) (PreH25 : (t <= n)) (PreH26 : (0 <= (t % ( na ) ))) (PreH27 : ((t % ( na ) ) < na)) (PreH28 : (0 <= (t % ( nb ) ))) (PreH29 : ((t % ( nb ) ) < nb)) (PreH30 : (0 <= score_a)) (PreH31 : (score_a <= t)) (PreH32 : (0 <= score_b)) (PreH33 : (score_b <= t)) (PreH34 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH35 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH36 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
  &&  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
  &&  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
).

Definition rps_partial_solve_wit_3_pure_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (score_b >= INT_MIN)) (PreH10 : (score_a >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (nb >= INT_MIN)) (PreH14 : (na >= INT_MIN)) (PreH15 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH16 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH17 : (t < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200)) (PreH20 : (1 <= na)) (PreH21 : (na <= 200)) (PreH22 : (1 <= nb)) (PreH23 : (nb <= 200)) (PreH24 : (0 <= t)) (PreH25 : (t <= n)) (PreH26 : (0 <= (t % ( na ) ))) (PreH27 : ((t % ( na ) ) < na)) (PreH28 : (0 <= (t % ( nb ) ))) (PreH29 : ((t % ( nb ) ) < nb)) (PreH30 : (0 <= score_a)) (PreH31 : (score_a <= t)) (PreH32 : (0 <= score_b)) (PreH33 : (score_b <= t)) (PreH34 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH35 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH36 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
.

Definition rps_partial_solve_wit_3_pure_split_goal_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (score_b >= INT_MIN)) (PreH10 : (score_a >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (nb >= INT_MIN)) (PreH14 : (na >= INT_MIN)) (PreH15 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH16 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH17 : (t < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200)) (PreH20 : (1 <= na)) (PreH21 : (na <= 200)) (PreH22 : (1 <= nb)) (PreH23 : (nb <= 200)) (PreH24 : (0 <= t)) (PreH25 : (t <= n)) (PreH26 : (0 <= (t % ( na ) ))) (PreH27 : ((t % ( na ) ) < na)) (PreH28 : (0 <= (t % ( nb ) ))) (PreH29 : ((t % ( nb ) ) < nb)) (PreH30 : (0 <= score_a)) (PreH31 : (score_a <= t)) (PreH32 : (0 <= score_b)) (PreH33 : (score_b <= t)) (PreH34 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH35 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH36 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
.

Definition rps_partial_solve_wit_3_pure_split_goal_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (score_b >= INT_MIN)) (PreH10 : (score_a >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (nb >= INT_MIN)) (PreH14 : (na >= INT_MIN)) (PreH15 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH16 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH17 : (t < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200)) (PreH20 : (1 <= na)) (PreH21 : (na <= 200)) (PreH22 : (1 <= nb)) (PreH23 : (nb <= 200)) (PreH24 : (0 <= t)) (PreH25 : (t <= n)) (PreH26 : (0 <= (t % ( na ) ))) (PreH27 : ((t % ( na ) ) < na)) (PreH28 : (0 <= (t % ( nb ) ))) (PreH29 : ((t % ( nb ) ) < nb)) (PreH30 : (0 <= score_a)) (PreH31 : (score_a <= t)) (PreH32 : (0 <= score_b)) (PreH33 : (score_b <= t)) (PreH34 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH35 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH36 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
.

Definition rps_partial_solve_wit_3_pure_split_goal_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (score_b >= INT_MIN)) (PreH10 : (score_a >= INT_MIN)) (PreH11 : (t >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (nb >= INT_MIN)) (PreH14 : (na >= INT_MIN)) (PreH15 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH16 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH17 : (t < n)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200)) (PreH20 : (1 <= na)) (PreH21 : (na <= 200)) (PreH22 : (1 <= nb)) (PreH23 : (nb <= 200)) (PreH24 : (0 <= t)) (PreH25 : (t <= n)) (PreH26 : (0 <= (t % ( na ) ))) (PreH27 : ((t % ( na ) ) < na)) (PreH28 : (0 <= (t % ( nb ) ))) (PreH29 : ((t % ( nb ) ) < nb)) (PreH30 : (0 <= score_a)) (PreH31 : (score_a <= t)) (PreH32 : (0 <= score_b)) (PreH33 : (score_b <= t)) (PreH34 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH35 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH36 : (RPSPre n la lb )),
  ((( &( "wa" ) )) # Int  |->_)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
.

Definition rps_partial_solve_wit_3_aux :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z)  (PreH1 : (t < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200)) (PreH4 : (1 <= na)) (PreH5 : (na <= 200)) (PreH6 : (1 <= nb)) (PreH7 : (nb <= 200)) (PreH8 : (0 <= t)) (PreH9 : (t <= n)) (PreH10 : (0 <= (t % ( na ) ))) (PreH11 : ((t % ( na ) ) < na)) (PreH12 : (0 <= (t % ( nb ) ))) (PreH13 : ((t % ( nb ) ) < nb)) (PreH14 : (0 <= score_a)) (PreH15 : (score_a <= t)) (PreH16 : (0 <= score_b)) (PreH17 : (score_b <= t)) (PreH18 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH19 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH20 : (RPSPre n la lb )),
  (IntArray.full b nb lb )
  **  (IntArray.full a na la )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
  &&  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
  &&  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
  &&  “ (t < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= n) ”
  &&  “ (0 <= (t % ( na ) )) ”
  &&  “ ((t % ( na ) ) < na) ”
  &&  “ (0 <= (t % ( nb ) )) ”
  &&  “ ((t % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a) ”
  &&  “ (score_a <= t) ”
  &&  “ (0 <= score_b) ”
  &&  “ (score_b <= t) ”
  &&  “ (score_a = (PeriodicScore (t) (la) (lb))) ”
  &&  “ (score_b = (PeriodicScore (t) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  (IntArray.full b nb lb )
  **  (IntArray.full a na la )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
.

Definition rps_partial_solve_wit_3 := rps_partial_solve_wit_3_pure -> rps_partial_solve_wit_3_aux.

Definition rps_partial_solve_wit_4_pure :=
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (t < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200)) (PreH7 : (1 <= na)) (PreH8 : (na <= 200)) (PreH9 : (1 <= nb)) (PreH10 : (nb <= 200)) (PreH11 : (0 <= t)) (PreH12 : (t <= n)) (PreH13 : (0 <= (t % ( na ) ))) (PreH14 : ((t % ( na ) ) < na)) (PreH15 : (0 <= (t % ( nb ) ))) (PreH16 : ((t % ( nb ) ) < nb)) (PreH17 : (0 <= score_a)) (PreH18 : (score_a <= t)) (PreH19 : (0 <= score_b)) (PreH20 : (score_b <= t)) (PreH21 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH22 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH23 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
  &&  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
) \/
(
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (score_b >= INT_MIN)) (PreH11 : (score_a >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (nb >= INT_MIN)) (PreH15 : (na >= INT_MIN)) (PreH16 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH17 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 1)) (PreH22 : (t < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 200)) (PreH25 : (1 <= na)) (PreH26 : (na <= 200)) (PreH27 : (1 <= nb)) (PreH28 : (nb <= 200)) (PreH29 : (0 <= t)) (PreH30 : (t <= n)) (PreH31 : (0 <= (t % ( na ) ))) (PreH32 : ((t % ( na ) ) < na)) (PreH33 : (0 <= (t % ( nb ) ))) (PreH34 : ((t % ( nb ) ) < nb)) (PreH35 : (0 <= score_a)) (PreH36 : (score_a <= t)) (PreH37 : (0 <= score_b)) (PreH38 : (score_b <= t)) (PreH39 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH40 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH41 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
  &&  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
  &&  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
).

Definition rps_partial_solve_wit_4_pure_split_goal_1 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (score_b >= INT_MIN)) (PreH11 : (score_a >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (nb >= INT_MIN)) (PreH15 : (na >= INT_MIN)) (PreH16 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH17 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 1)) (PreH22 : (t < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 200)) (PreH25 : (1 <= na)) (PreH26 : (na <= 200)) (PreH27 : (1 <= nb)) (PreH28 : (nb <= 200)) (PreH29 : (0 <= t)) (PreH30 : (t <= n)) (PreH31 : (0 <= (t % ( na ) ))) (PreH32 : ((t % ( na ) ) < na)) (PreH33 : (0 <= (t % ( nb ) ))) (PreH34 : ((t % ( nb ) ) < nb)) (PreH35 : (0 <= score_a)) (PreH36 : (score_a <= t)) (PreH37 : (0 <= score_b)) (PreH38 : (score_b <= t)) (PreH39 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH40 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH41 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
.

Definition rps_partial_solve_wit_4_pure_split_goal_2 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (score_b >= INT_MIN)) (PreH11 : (score_a >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (nb >= INT_MIN)) (PreH15 : (na >= INT_MIN)) (PreH16 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH17 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 1)) (PreH22 : (t < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 200)) (PreH25 : (1 <= na)) (PreH26 : (na <= 200)) (PreH27 : (1 <= nb)) (PreH28 : (nb <= 200)) (PreH29 : (0 <= t)) (PreH30 : (t <= n)) (PreH31 : (0 <= (t % ( na ) ))) (PreH32 : ((t % ( na ) ) < na)) (PreH33 : (0 <= (t % ( nb ) ))) (PreH34 : ((t % ( nb ) ) < nb)) (PreH35 : (0 <= score_a)) (PreH36 : (score_a <= t)) (PreH37 : (0 <= score_b)) (PreH38 : (score_b <= t)) (PreH39 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH40 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH41 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
.

Definition rps_partial_solve_wit_4_pure_split_goal_3 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (score_b >= INT_MIN)) (PreH11 : (score_a >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (nb >= INT_MIN)) (PreH15 : (na >= INT_MIN)) (PreH16 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH17 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 1)) (PreH22 : (t < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 200)) (PreH25 : (1 <= na)) (PreH26 : (na <= 200)) (PreH27 : (1 <= nb)) (PreH28 : (nb <= 200)) (PreH29 : (0 <= t)) (PreH30 : (t <= n)) (PreH31 : (0 <= (t % ( na ) ))) (PreH32 : ((t % ( na ) ) < na)) (PreH33 : (0 <= (t % ( nb ) ))) (PreH34 : ((t % ( nb ) ) < nb)) (PreH35 : (0 <= score_a)) (PreH36 : (score_a <= t)) (PreH37 : (0 <= score_b)) (PreH38 : (score_b <= t)) (PreH39 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH40 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH41 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
.

Definition rps_partial_solve_wit_4_pure_split_goal_4 :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (score_b <= INT_MAX)) (PreH2 : (score_a <= INT_MAX)) (PreH3 : (t <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (nb <= INT_MAX)) (PreH6 : (na <= INT_MAX)) (PreH7 : ((Znth (t % ( na ) ) la 0) <= INT_MAX)) (PreH8 : ((Znth (t % ( nb ) ) lb 0) <= INT_MAX)) (PreH9 : (retval <= INT_MAX)) (PreH10 : (score_b >= INT_MIN)) (PreH11 : (score_a >= INT_MIN)) (PreH12 : (t >= INT_MIN)) (PreH13 : (n >= INT_MIN)) (PreH14 : (nb >= INT_MIN)) (PreH15 : (na >= INT_MIN)) (PreH16 : ((Znth (t % ( na ) ) la 0) >= INT_MIN)) (PreH17 : ((Znth (t % ( nb ) ) lb 0) >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH20 : (0 <= retval)) (PreH21 : (retval <= 1)) (PreH22 : (t < n)) (PreH23 : (1 <= n)) (PreH24 : (n <= 200)) (PreH25 : (1 <= na)) (PreH26 : (na <= 200)) (PreH27 : (1 <= nb)) (PreH28 : (nb <= 200)) (PreH29 : (0 <= t)) (PreH30 : (t <= n)) (PreH31 : (0 <= (t % ( na ) ))) (PreH32 : ((t % ( na ) ) < na)) (PreH33 : (0 <= (t % ( nb ) ))) (PreH34 : ((t % ( nb ) ) < nb)) (PreH35 : (0 <= score_a)) (PreH36 : (score_a <= t)) (PreH37 : (0 <= score_b)) (PreH38 : (score_b <= t)) (PreH39 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH40 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH41 : (RPSPre n la lb )),
  ((( &( "wb" ) )) # Int  |->_)
  **  ((( &( "wa" ) )) # Int  |-> retval)
  **  (IntArray.full b nb lb )
  **  ((( &( "y" ) )) # Int  |-> (Znth (t % ( nb ) ) lb 0))
  **  (IntArray.full a na la )
  **  ((( &( "x" ) )) # Int  |-> (Znth (t % ( na ) ) la 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "na" ) )) # Int  |-> na)
  **  ((( &( "nb" ) )) # Int  |-> nb)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "out_a" ) )) # Ptr  |-> out_a)
  **  ((( &( "out_b" ) )) # Ptr  |-> out_b)
  **  ((( &( "t" ) )) # Int  |-> t)
  **  ((( &( "score_a" ) )) # Int  |-> score_a)
  **  ((( &( "score_b" ) )) # Int  |-> score_b)
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
.

Definition rps_partial_solve_wit_4_aux :=
forall (la: (@list Z)) (lb: (@list Z)) (a: Z) (na: Z) (b: Z) (nb: Z) (n: Z) (out_a: Z) (out_b: Z) (t: Z) (score_a: Z) (score_b: Z) (retval: Z)  (PreH1 : (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : (t < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200)) (PreH7 : (1 <= na)) (PreH8 : (na <= 200)) (PreH9 : (1 <= nb)) (PreH10 : (nb <= 200)) (PreH11 : (0 <= t)) (PreH12 : (t <= n)) (PreH13 : (0 <= (t % ( na ) ))) (PreH14 : ((t % ( na ) ) < na)) (PreH15 : (0 <= (t % ( nb ) ))) (PreH16 : ((t % ( nb ) ) < nb)) (PreH17 : (0 <= score_a)) (PreH18 : (score_a <= t)) (PreH19 : (0 <= score_b)) (PreH20 : (score_b <= t)) (PreH21 : (score_a = (PeriodicScore (t) (la) (lb)))) (PreH22 : (score_b = (PeriodicScore (t) (lb) (la)))) (PreH23 : (RPSPre n la lb )),
  (IntArray.full b nb lb )
  **  (IntArray.full a na la )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
|--
  “ (0 <= (Znth (t % ( nb ) ) lb 0)) ”
  &&  “ ((Znth (t % ( nb ) ) lb 0) <= 4) ”
  &&  “ (0 <= (Znth (t % ( na ) ) la 0)) ”
  &&  “ ((Znth (t % ( na ) ) la 0) <= 4) ”
  &&  “ (retval = (RPSPoint ((Znth (t % ( na ) ) la 0)) ((Znth (t % ( nb ) ) lb 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ (t < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200) ”
  &&  “ (1 <= na) ”
  &&  “ (na <= 200) ”
  &&  “ (1 <= nb) ”
  &&  “ (nb <= 200) ”
  &&  “ (0 <= t) ”
  &&  “ (t <= n) ”
  &&  “ (0 <= (t % ( na ) )) ”
  &&  “ ((t % ( na ) ) < na) ”
  &&  “ (0 <= (t % ( nb ) )) ”
  &&  “ ((t % ( nb ) ) < nb) ”
  &&  “ (0 <= score_a) ”
  &&  “ (score_a <= t) ”
  &&  “ (0 <= score_b) ”
  &&  “ (score_b <= t) ”
  &&  “ (score_a = (PeriodicScore (t) (la) (lb))) ”
  &&  “ (score_b = (PeriodicScore (t) (lb) (la))) ”
  &&  “ (RPSPre n la lb ) ”
  &&  (IntArray.full b nb lb )
  **  (IntArray.full a na la )
  **  ((out_a) # Int  |->_)
  **  ((out_b) # Int  |->_)
.

Definition rps_partial_solve_wit_4 := rps_partial_solve_wit_4_pure -> rps_partial_solve_wit_4_aux.

Module Type VC_Correct.


Axiom proof_of_rps_win_safety_wit_1 : rps_win_safety_wit_1.
Axiom proof_of_rps_win_safety_wit_2 : rps_win_safety_wit_2.
Axiom proof_of_rps_win_safety_wit_3 : rps_win_safety_wit_3.
Axiom proof_of_rps_win_safety_wit_4 : rps_win_safety_wit_4.
Axiom proof_of_rps_win_safety_wit_5 : rps_win_safety_wit_5.
Axiom proof_of_rps_win_safety_wit_6 : rps_win_safety_wit_6.
Axiom proof_of_rps_win_safety_wit_7 : rps_win_safety_wit_7.
Axiom proof_of_rps_win_safety_wit_8 : rps_win_safety_wit_8.
Axiom proof_of_rps_win_safety_wit_9 : rps_win_safety_wit_9.
Axiom proof_of_rps_win_safety_wit_10 : rps_win_safety_wit_10.
Axiom proof_of_rps_win_safety_wit_11 : rps_win_safety_wit_11.
Axiom proof_of_rps_win_safety_wit_12 : rps_win_safety_wit_12.
Axiom proof_of_rps_win_safety_wit_13 : rps_win_safety_wit_13.
Axiom proof_of_rps_win_safety_wit_14 : rps_win_safety_wit_14.
Axiom proof_of_rps_win_safety_wit_15 : rps_win_safety_wit_15.
Axiom proof_of_rps_win_safety_wit_16 : rps_win_safety_wit_16.
Axiom proof_of_rps_win_safety_wit_17 : rps_win_safety_wit_17.
Axiom proof_of_rps_win_safety_wit_18 : rps_win_safety_wit_18.
Axiom proof_of_rps_win_safety_wit_19 : rps_win_safety_wit_19.
Axiom proof_of_rps_win_safety_wit_20 : rps_win_safety_wit_20.
Axiom proof_of_rps_win_safety_wit_21 : rps_win_safety_wit_21.
Axiom proof_of_rps_win_safety_wit_22 : rps_win_safety_wit_22.
Axiom proof_of_rps_win_safety_wit_23 : rps_win_safety_wit_23.
Axiom proof_of_rps_win_safety_wit_24 : rps_win_safety_wit_24.
Axiom proof_of_rps_win_safety_wit_25 : rps_win_safety_wit_25.
Axiom proof_of_rps_win_safety_wit_26 : rps_win_safety_wit_26.
Axiom proof_of_rps_win_safety_wit_27 : rps_win_safety_wit_27.
Axiom proof_of_rps_win_safety_wit_28 : rps_win_safety_wit_28.
Axiom proof_of_rps_win_safety_wit_29 : rps_win_safety_wit_29.
Axiom proof_of_rps_win_safety_wit_30 : rps_win_safety_wit_30.
Axiom proof_of_rps_win_safety_wit_31 : rps_win_safety_wit_31.
Axiom proof_of_rps_win_safety_wit_32 : rps_win_safety_wit_32.
Axiom proof_of_rps_win_safety_wit_33 : rps_win_safety_wit_33.
Axiom proof_of_rps_win_safety_wit_34 : rps_win_safety_wit_34.
Axiom proof_of_rps_win_safety_wit_35 : rps_win_safety_wit_35.
Axiom proof_of_rps_win_safety_wit_36 : rps_win_safety_wit_36.
Axiom proof_of_rps_win_safety_wit_37 : rps_win_safety_wit_37.
Axiom proof_of_rps_win_safety_wit_38 : rps_win_safety_wit_38.
Axiom proof_of_rps_win_safety_wit_39 : rps_win_safety_wit_39.
Axiom proof_of_rps_win_safety_wit_40 : rps_win_safety_wit_40.
Axiom proof_of_rps_win_safety_wit_41 : rps_win_safety_wit_41.
Axiom proof_of_rps_win_safety_wit_42 : rps_win_safety_wit_42.
Axiom proof_of_rps_win_safety_wit_43 : rps_win_safety_wit_43.
Axiom proof_of_rps_win_safety_wit_44 : rps_win_safety_wit_44.
Axiom proof_of_rps_win_safety_wit_45 : rps_win_safety_wit_45.
Axiom proof_of_rps_win_safety_wit_46 : rps_win_safety_wit_46.
Axiom proof_of_rps_win_safety_wit_47 : rps_win_safety_wit_47.
Axiom proof_of_rps_win_safety_wit_48 : rps_win_safety_wit_48.
Axiom proof_of_rps_win_safety_wit_49 : rps_win_safety_wit_49.
Axiom proof_of_rps_win_safety_wit_50 : rps_win_safety_wit_50.
Axiom proof_of_rps_win_safety_wit_51 : rps_win_safety_wit_51.
Axiom proof_of_rps_win_return_wit_1 : rps_win_return_wit_1.
Axiom proof_of_rps_win_return_wit_2 : rps_win_return_wit_2.
Axiom proof_of_rps_win_return_wit_3 : rps_win_return_wit_3.
Axiom proof_of_rps_win_return_wit_4 : rps_win_return_wit_4.
Axiom proof_of_rps_win_return_wit_5 : rps_win_return_wit_5.
Axiom proof_of_rps_win_return_wit_6 : rps_win_return_wit_6.
Axiom proof_of_rps_win_return_wit_7 : rps_win_return_wit_7.
Axiom proof_of_rps_win_return_wit_8 : rps_win_return_wit_8.
Axiom proof_of_rps_win_return_wit_9 : rps_win_return_wit_9.
Axiom proof_of_rps_win_return_wit_10 : rps_win_return_wit_10.
Axiom proof_of_rps_win_return_wit_11 : rps_win_return_wit_11.
Axiom proof_of_rps_win_return_wit_12 : rps_win_return_wit_12.
Axiom proof_of_rps_win_return_wit_13 : rps_win_return_wit_13.
Axiom proof_of_rps_win_return_wit_14 : rps_win_return_wit_14.
Axiom proof_of_rps_win_return_wit_15 : rps_win_return_wit_15.
Axiom proof_of_rps_safety_wit_1 : rps_safety_wit_1.
Axiom proof_of_rps_safety_wit_2 : rps_safety_wit_2.
Axiom proof_of_rps_safety_wit_3 : rps_safety_wit_3.
Axiom proof_of_rps_safety_wit_4 : rps_safety_wit_4.
Axiom proof_of_rps_safety_wit_5 : rps_safety_wit_5.
Axiom proof_of_rps_safety_wit_6 : rps_safety_wit_6.
Axiom proof_of_rps_safety_wit_7 : rps_safety_wit_7.
Axiom proof_of_rps_safety_wit_8 : rps_safety_wit_8.
Axiom proof_of_rps_safety_wit_9 : rps_safety_wit_9.
Axiom proof_of_rps_entail_wit_1 : rps_entail_wit_1.
Axiom proof_of_rps_entail_wit_2 : rps_entail_wit_2.
Axiom proof_of_rps_return_wit_1 : rps_return_wit_1.
Axiom proof_of_rps_partial_solve_wit_1 : rps_partial_solve_wit_1.
Axiom proof_of_rps_partial_solve_wit_2 : rps_partial_solve_wit_2.
Axiom proof_of_rps_partial_solve_wit_3_pure : rps_partial_solve_wit_3_pure.
Axiom proof_of_rps_partial_solve_wit_3 : rps_partial_solve_wit_3.
Axiom proof_of_rps_partial_solve_wit_4_pure : rps_partial_solve_wit_4_pure.
Axiom proof_of_rps_partial_solve_wit_4 : rps_partial_solve_wit_4.

End VC_Correct.
