From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P013_1744C_traffic_light_c_program.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P013_1744C_traffic_light_c_program_spec.
Import P013_1744C_traffic_light_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P013_1744C_traffic_light_lib.
Local Open Scope sac_scope.

(*----- Function solver -----*)

Definition solver_safety_wit_1_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (n = ((@Zlength Z) (lights)))) (PreH2 : (1 <= ((@Zlength Z) (lights)))) (PreH3 : (((@Zlength Z) (lights)) <= 200000)) (PreH4 : (c = 114)) (PreH5 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH6 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition solver_safety_wit_2_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (n = ((@Zlength Z) (lights)))) (PreH2 : (1 <= ((@Zlength Z) (lights)))) (PreH3 : (((@Zlength Z) (lights)) <= 200000)) (PreH4 : (c = 121)) (PreH5 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH6 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition solver_safety_wit_3_green :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (n = ((@Zlength Z) (lights)))) (PreH2 : (1 <= ((@Zlength Z) (lights)))) (PreH3 : (((@Zlength Z) (lights)) <= 200000)) (PreH4 : (c = 103)) (PreH5 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH6 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition solver_safety_wit_4_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_5_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_6_green :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_7_green :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_8_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "next_green" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_9_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "next_green" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "next_green" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition solver_safety_wit_11_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "next_green" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_13_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "ans" ) )) # Int  |->_)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (((2 * n ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * n ) - 1 )) ”
.

Definition solver_safety_wit_15_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_16_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_17_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (((2 * n ) - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * n ) - 1 )) ”
.

Definition solver_safety_wit_19_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition solver_safety_wit_20_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_21_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "next_green" ) )) # Int  |-> (-1))
  **  ((( &( "ans" ) )) # Int  |-> 0)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "c" ) )) # Char  |-> c)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (n_2 = ((@Zlength Z) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 114)) (PreH5 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH6 : (Pre c_2 lights )) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2 ))) (PreH13 : (TrafficScanState c_2 lights i ans next_green )) (PreH14 : (c <> 103)) (PreH15 : (n = ((@Zlength Z) (lights)))) (PreH16 : (1 <= ((@Zlength Z) (lights)))) (PreH17 : (((@Zlength Z) (lights)) <= 200000)) (PreH18 : (c = 114)) (PreH19 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH20 : (Pre c lights )),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_23_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (n_2 = ((@Zlength Z) (lights)))) (PreH2 : (1 <= n_2)) (PreH3 : (n_2 <= 200000)) (PreH4 : (c_2 = 121)) (PreH5 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH6 : (Pre c_2 lights )) (PreH7 : ((-1) <= i)) (PreH8 : (i < (2 * n_2 ))) (PreH9 : (0 <= ans)) (PreH10 : (ans <= n_2)) (PreH11 : ((-1) <= next_green)) (PreH12 : (next_green < (2 * n_2 ))) (PreH13 : (TrafficScanState c_2 lights i ans next_green )) (PreH14 : (c <> 103)) (PreH15 : (n = ((@Zlength Z) (lights)))) (PreH16 : (1 <= ((@Zlength Z) (lights)))) (PreH17 : (((@Zlength Z) (lights)) <= 200000)) (PreH18 : (c = 121)) (PreH19 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH20 : (Pre c lights )),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_24_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  ((( &( "ch" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i <> (INT_MIN)) \/ (n_2 <> (-1))) ”
  &&  “ (n_2 <> 0) ”
.

Definition solver_safety_wit_25_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  ((( &( "ch" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i <> (INT_MIN)) \/ (n_2 <> (-1))) ”
  &&  “ (n_2 <> 0) ”
.

Definition solver_safety_wit_26_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition solver_safety_wit_27_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (103 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 103) ”
.

Definition solver_safety_wit_28_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_29_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ False ”
.

Definition solver_safety_wit_30_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((next_green - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_green - i )) ”
.

Definition solver_safety_wit_31_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((next_green - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_green - i )) ”
.

Definition solver_safety_wit_32_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((next_green - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_green - i )) ”
.

Definition solver_safety_wit_33_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "ch" ) )) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((next_green - i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (next_green - i )) ”
.

Definition solver_safety_wit_34_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> (next_green - i ))
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_35_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> (next_green - i ))
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> (next_green - i ))
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_37_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> (next_green - i ))
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_39_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_41_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_43_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_45_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_47_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_49_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> i)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_51_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_53_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_55_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_57_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  “ ((-1) <= ((2 * n ) - 1 )) ”
  &&  “ (((2 * n ) - 1 ) < (2 * n )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (2 * n )) ”
  &&  “ (TrafficScanState c lights ((2 * n ) - 1 ) 0 (-1) ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights ((2 * n ) - 1 ) 0 (-1) ) ”
  &&  emp
).

Definition solver_entail_wit_1_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (TrafficScanState 114 lights ((2 * n ) - 1 ) 0 (-1) )
.

Definition solver_entail_wit_2_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  “ ((-1) <= ((2 * n ) - 1 )) ”
  &&  “ (((2 * n ) - 1 ) < (2 * n )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((-1) <= (-1)) ”
  &&  “ ((-1) < (2 * n )) ”
  &&  “ (TrafficScanState c lights ((2 * n ) - 1 ) 0 (-1) ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights ((2 * n ) - 1 ) 0 (-1) ) ”
  &&  emp
).

Definition solver_entail_wit_2_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c <> 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (TrafficScanState 121 lights ((2 * n ) - 1 ) 0 (-1) )
.

Definition solver_entail_wit_3_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= (i % ( n_2 ) )) ”
  &&  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (next_green <= INT_MAX) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (next_green >= INT_MIN) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights i ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (0 <= (i % ( n_2 ) )) ”
  &&  emp
).

Definition solver_entail_wit_3_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  ((i % ( n_2 ) ) < n_2)
.

Definition solver_entail_wit_3_red_split_goal_2 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (0 <= (i % ( n_2 ) ))
.

Definition solver_entail_wit_4_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= (i % ( n_2 ) )) ”
  &&  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (next_green <= INT_MAX) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (next_green >= INT_MIN) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights i ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n" ) )) # Int  |-> n_2)
  **  ((( &( "c" ) )) # Char  |-> c_2)
  **  ((( &( "ans" ) )) # Int  |-> ans)
  **  ((( &( "next_green" ) )) # Int  |-> next_green)
  **  ((( &( "s" ) )) # Ptr  |-> s)
  **  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (0 <= (i % ( n_2 ) )) ”
  &&  emp
).

Definition solver_entail_wit_4_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  ((i % ( n_2 ) ) < n_2)
.

Definition solver_entail_wit_4_yellow_split_goal_2 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (next_green <= INT_MAX)) (PreH2 : (ans <= INT_MAX)) (PreH3 : (i <= INT_MAX)) (PreH4 : (n_2 <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= INT_MIN)) (PreH8 : (n_2 >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (0 <= (i % ( n_2 ) ))
.

Definition solver_entail_wit_5_1_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= (next_green - i )) ”
  &&  “ ((next_green - i ) <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) (next_green - i ) next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) (next_green - i ) next_green ) ”
  &&  “ ((next_green - i ) <= n_2) ”
  &&  emp
).

Definition solver_entail_wit_5_1_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) (next_green - i ) next_green )
.

Definition solver_entail_wit_5_1_red_split_goal_2 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  ((next_green - i ) <= n_2)
.

Definition solver_entail_wit_5_2_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_5_2_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) ans next_green )
.

Definition solver_entail_wit_5_3_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans i ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) ans i ) ”
  &&  emp
).

Definition solver_entail_wit_5_3_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 114)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 114)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) ans i )
.

Definition solver_entail_wit_5_4_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans i ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) ans i ) ”
  &&  emp
).

Definition solver_entail_wit_5_4_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) ans i )
.

Definition solver_entail_wit_5_5_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_5_5_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 114)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 114)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) ans next_green )
.

Definition solver_entail_wit_5_6_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 114 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_5_6_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 114)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 114)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (TrafficScanState 114 lights (i - 1 ) ans next_green )
.

Definition solver_entail_wit_6_1_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= (next_green - i )) ”
  &&  “ ((next_green - i ) <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) (next_green - i ) next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) (next_green - i ) next_green ) ”
  &&  “ ((next_green - i ) <= n_2) ”
  &&  emp
).

Definition solver_entail_wit_6_1_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) (next_green - i ) next_green )
.

Definition solver_entail_wit_6_1_yellow_split_goal_2 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) > ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  ((next_green - i ) <= n_2)
.

Definition solver_entail_wit_6_2_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_6_2_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) ans next_green )
.

Definition solver_entail_wit_6_3_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans i ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) ans i ) ”
  &&  emp
).

Definition solver_entail_wit_6_3_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> c_2)) (PreH2 : (i < n_2)) (PreH3 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH4 : (0 <= (i % ( n_2 ) ))) (PreH5 : ((i % ( n_2 ) ) < n_2)) (PreH6 : (next_green <= INT_MAX)) (PreH7 : (ans <= INT_MAX)) (PreH8 : (next_green >= INT_MIN)) (PreH9 : (ans >= INT_MIN)) (PreH10 : (i >= 0)) (PreH11 : (n_2 = ((@Zlength Z) (lights)))) (PreH12 : (1 <= n_2)) (PreH13 : (n_2 <= 200000)) (PreH14 : (c_2 = 121)) (PreH15 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH16 : (Pre c_2 lights )) (PreH17 : ((-1) <= i)) (PreH18 : (i < (2 * n_2 ))) (PreH19 : (0 <= ans)) (PreH20 : (ans <= n_2)) (PreH21 : ((-1) <= next_green)) (PreH22 : (next_green < (2 * n_2 ))) (PreH23 : (TrafficScanState c_2 lights i ans next_green )) (PreH24 : (c <> 103)) (PreH25 : (n = ((@Zlength Z) (lights)))) (PreH26 : (1 <= ((@Zlength Z) (lights)))) (PreH27 : (((@Zlength Z) (lights)) <= 200000)) (PreH28 : (c = 121)) (PreH29 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH30 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) ans i )
.

Definition solver_entail_wit_6_4_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans i ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) ans i ) ”
  &&  emp
).

Definition solver_entail_wit_6_4_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) ans i )
.

Definition solver_entail_wit_6_5_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_6_5_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i >= n_2)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH3 : (0 <= (i % ( n_2 ) ))) (PreH4 : ((i % ( n_2 ) ) < n_2)) (PreH5 : (next_green <= INT_MAX)) (PreH6 : (ans <= INT_MAX)) (PreH7 : (next_green >= INT_MIN)) (PreH8 : (ans >= INT_MIN)) (PreH9 : (i >= 0)) (PreH10 : (n_2 = ((@Zlength Z) (lights)))) (PreH11 : (1 <= n_2)) (PreH12 : (n_2 <= 200000)) (PreH13 : (c_2 = 121)) (PreH14 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH15 : (Pre c_2 lights )) (PreH16 : ((-1) <= i)) (PreH17 : (i < (2 * n_2 ))) (PreH18 : (0 <= ans)) (PreH19 : (ans <= n_2)) (PreH20 : ((-1) <= next_green)) (PreH21 : (next_green < (2 * n_2 ))) (PreH22 : (TrafficScanState c_2 lights i ans next_green )) (PreH23 : (c <> 103)) (PreH24 : (n = ((@Zlength Z) (lights)))) (PreH25 : (1 <= ((@Zlength Z) (lights)))) (PreH26 : (((@Zlength Z) (lights)) <= 200000)) (PreH27 : (c = 121)) (PreH28 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH29 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) ans next_green )
.

Definition solver_entail_wit_6_6_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= (i - 1 )) ”
  &&  “ ((i - 1 ) < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights (i - 1 ) ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  TT && emp 
|--
  “ (TrafficScanState 121 lights (i - 1 ) ans next_green ) ”
  &&  emp
).

Definition solver_entail_wit_6_6_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : ((next_green - i ) <= ans)) (PreH2 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) = c_2)) (PreH3 : (i < n_2)) (PreH4 : ((Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0) <> 103)) (PreH5 : (0 <= (i % ( n_2 ) ))) (PreH6 : ((i % ( n_2 ) ) < n_2)) (PreH7 : (next_green <= INT_MAX)) (PreH8 : (ans <= INT_MAX)) (PreH9 : (next_green >= INT_MIN)) (PreH10 : (ans >= INT_MIN)) (PreH11 : (i >= 0)) (PreH12 : (n_2 = ((@Zlength Z) (lights)))) (PreH13 : (1 <= n_2)) (PreH14 : (n_2 <= 200000)) (PreH15 : (c_2 = 121)) (PreH16 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH17 : (Pre c_2 lights )) (PreH18 : ((-1) <= i)) (PreH19 : (i < (2 * n_2 ))) (PreH20 : (0 <= ans)) (PreH21 : (ans <= n_2)) (PreH22 : ((-1) <= next_green)) (PreH23 : (next_green < (2 * n_2 ))) (PreH24 : (TrafficScanState c_2 lights i ans next_green )) (PreH25 : (c <> 103)) (PreH26 : (n = ((@Zlength Z) (lights)))) (PreH27 : (1 <= ((@Zlength Z) (lights)))) (PreH28 : (((@Zlength Z) (lights)) <= 200000)) (PreH29 : (c = 121)) (PreH30 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH31 : (Pre c lights )),
  (TrafficScanState 121 lights (i - 1 ) ans next_green )
.

Definition solver_return_wit_1_red :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (Spec c lights ans ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  TT && emp 
|--
  “ (Spec 114 lights ans ) ”
  &&  emp
).

Definition solver_return_wit_1_red_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 114)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 114)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  (Spec 114 lights ans )
.

Definition solver_return_wit_2_yellow :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (Spec c lights ans ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  TT && emp 
|--
  “ (Spec 121 lights ans ) ”
  &&  emp
).

Definition solver_return_wit_2_yellow_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (i < 0)) (PreH2 : (n_2 = ((@Zlength Z) (lights)))) (PreH3 : (1 <= n_2)) (PreH4 : (n_2 <= 200000)) (PreH5 : (c_2 = 121)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c_2 lights )) (PreH8 : ((-1) <= i)) (PreH9 : (i < (2 * n_2 ))) (PreH10 : (0 <= ans)) (PreH11 : (ans <= n_2)) (PreH12 : ((-1) <= next_green)) (PreH13 : (next_green < (2 * n_2 ))) (PreH14 : (TrafficScanState c_2 lights i ans next_green )) (PreH15 : (c <> 103)) (PreH16 : (n = ((@Zlength Z) (lights)))) (PreH17 : (1 <= ((@Zlength Z) (lights)))) (PreH18 : (((@Zlength Z) (lights)) <= 200000)) (PreH19 : (c = 121)) (PreH20 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH21 : (Pre c lights )),
  (Spec 121 lights ans )
.

Definition solver_return_wit_3_green :=
(
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (Spec c lights 0 ) ”
  &&  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
) \/
(
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  TT && emp 
|--
  “ (Spec 103 lights 0 ) ”
  &&  emp
).

Definition solver_return_wit_3_green_split_goal_1 :=
forall (lights: (@list Z)) (n: Z) (c: Z)  (PreH1 : (c = 103)) (PreH2 : (n = ((@Zlength Z) (lights)))) (PreH3 : (1 <= ((@Zlength Z) (lights)))) (PreH4 : (((@Zlength Z) (lights)) <= 200000)) (PreH5 : (c = 103)) (PreH6 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH7 : (Pre c lights )),
  (Spec 103 lights 0 )
.

Definition solver_partial_solve_wit_1_red :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 114)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 114)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= (i % ( n_2 ) )) ”
  &&  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (next_green <= INT_MAX) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (next_green >= INT_MIN) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights i ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 114) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (((s + ((i % ( n_2 ) ) * sizeof(CHAR)))) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (i % ( n_2 ) ) 0 (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
.

Definition solver_partial_solve_wit_2_yellow :=
forall (lights: (@list Z)) (s: Z) (n: Z) (c: Z) (n_2: Z) (c_2: Z) (i: Z) (ans: Z) (next_green: Z)  (PreH1 : (0 <= (i % ( n_2 ) ))) (PreH2 : ((i % ( n_2 ) ) < n_2)) (PreH3 : (next_green <= INT_MAX)) (PreH4 : (ans <= INT_MAX)) (PreH5 : (next_green >= INT_MIN)) (PreH6 : (ans >= INT_MIN)) (PreH7 : (i >= 0)) (PreH8 : (n_2 = ((@Zlength Z) (lights)))) (PreH9 : (1 <= n_2)) (PreH10 : (n_2 <= 200000)) (PreH11 : (c_2 = 121)) (PreH12 : forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH13 : (Pre c_2 lights )) (PreH14 : ((-1) <= i)) (PreH15 : (i < (2 * n_2 ))) (PreH16 : (0 <= ans)) (PreH17 : (ans <= n_2)) (PreH18 : ((-1) <= next_green)) (PreH19 : (next_green < (2 * n_2 ))) (PreH20 : (TrafficScanState c_2 lights i ans next_green )) (PreH21 : (c <> 103)) (PreH22 : (n = ((@Zlength Z) (lights)))) (PreH23 : (1 <= ((@Zlength Z) (lights)))) (PreH24 : (((@Zlength Z) (lights)) <= 200000)) (PreH25 : (c = 121)) (PreH26 : forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103)))) (PreH27 : (Pre c lights )),
  (CharArray.full s (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
|--
  “ (0 <= (i % ( n_2 ) )) ”
  &&  “ ((i % ( n_2 ) ) < n_2) ”
  &&  “ (next_green <= INT_MAX) ”
  &&  “ (ans <= INT_MAX) ”
  &&  “ (next_green >= INT_MIN) ”
  &&  “ (ans >= INT_MIN) ”
  &&  “ (i >= 0) ”
  &&  “ (n_2 = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= n_2) ”
  &&  “ (n_2 <= 200000) ”
  &&  “ (c_2 = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < n_2)) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c_2 lights ) ”
  &&  “ ((-1) <= i) ”
  &&  “ (i < (2 * n_2 )) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= n_2) ”
  &&  “ ((-1) <= next_green) ”
  &&  “ (next_green < (2 * n_2 )) ”
  &&  “ (TrafficScanState c_2 lights i ans next_green ) ”
  &&  “ (c <> 103) ”
  &&  “ (n = ((@Zlength Z) (lights))) ”
  &&  “ (1 <= ((@Zlength Z) (lights))) ”
  &&  “ (((@Zlength Z) (lights)) <= 200000) ”
  &&  “ (c = 121) ”
  &&  “ forall (idx : Z), (((0 <= idx) /\ (idx < ((@Zlength Z) (lights)))) -> ((((Znth idx lights 0) = 114) \/ ((Znth idx lights 0) = 121)) \/ ((Znth idx lights 0) = 103))) ”
  &&  “ (Pre c lights ) ”
  &&  (((s + ((i % ( n_2 ) ) * sizeof(CHAR)))) # Char  |-> (Znth (i % ( n_2 ) ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) 0))
  **  (CharArray.missing_i s (i % ( n_2 ) ) 0 (n + 1 ) ((@app Z) (lights) (((@cons Z) (0) ((@nil Z))))) )
  **  (CharArray.undef_seg s (n + 1 ) 200005 )
.

Module Type VC_Correct.

Include string_Strategy_Correct.

Axiom proof_of_solver_safety_wit_1_red : solver_safety_wit_1_red.
Axiom proof_of_solver_safety_wit_2_yellow : solver_safety_wit_2_yellow.
Axiom proof_of_solver_safety_wit_3_green : solver_safety_wit_3_green.
Axiom proof_of_solver_safety_wit_4_red : solver_safety_wit_4_red.
Axiom proof_of_solver_safety_wit_5_yellow : solver_safety_wit_5_yellow.
Axiom proof_of_solver_safety_wit_6_green : solver_safety_wit_6_green.
Axiom proof_of_solver_safety_wit_7_green : solver_safety_wit_7_green.
Axiom proof_of_solver_safety_wit_8_red : solver_safety_wit_8_red.
Axiom proof_of_solver_safety_wit_9_red : solver_safety_wit_9_red.
Axiom proof_of_solver_safety_wit_10_yellow : solver_safety_wit_10_yellow.
Axiom proof_of_solver_safety_wit_11_yellow : solver_safety_wit_11_yellow.
Axiom proof_of_solver_safety_wit_12_red : solver_safety_wit_12_red.
Axiom proof_of_solver_safety_wit_13_yellow : solver_safety_wit_13_yellow.
Axiom proof_of_solver_safety_wit_14_red : solver_safety_wit_14_red.
Axiom proof_of_solver_safety_wit_15_red : solver_safety_wit_15_red.
Axiom proof_of_solver_safety_wit_16_red : solver_safety_wit_16_red.
Axiom proof_of_solver_safety_wit_17_red : solver_safety_wit_17_red.
Axiom proof_of_solver_safety_wit_18_yellow : solver_safety_wit_18_yellow.
Axiom proof_of_solver_safety_wit_19_yellow : solver_safety_wit_19_yellow.
Axiom proof_of_solver_safety_wit_20_yellow : solver_safety_wit_20_yellow.
Axiom proof_of_solver_safety_wit_21_yellow : solver_safety_wit_21_yellow.
Axiom proof_of_solver_safety_wit_22_red : solver_safety_wit_22_red.
Axiom proof_of_solver_safety_wit_23_yellow : solver_safety_wit_23_yellow.
Axiom proof_of_solver_safety_wit_24_red : solver_safety_wit_24_red.
Axiom proof_of_solver_safety_wit_25_yellow : solver_safety_wit_25_yellow.
Axiom proof_of_solver_safety_wit_26_red : solver_safety_wit_26_red.
Axiom proof_of_solver_safety_wit_27_yellow : solver_safety_wit_27_yellow.
Axiom proof_of_solver_safety_wit_28_yellow : solver_safety_wit_28_yellow.
Axiom proof_of_solver_safety_wit_29_red : solver_safety_wit_29_red.
Axiom proof_of_solver_safety_wit_30_red : solver_safety_wit_30_red.
Axiom proof_of_solver_safety_wit_31_yellow : solver_safety_wit_31_yellow.
Axiom proof_of_solver_safety_wit_32_red : solver_safety_wit_32_red.
Axiom proof_of_solver_safety_wit_33_yellow : solver_safety_wit_33_yellow.
Axiom proof_of_solver_safety_wit_34_red : solver_safety_wit_34_red.
Axiom proof_of_solver_safety_wit_35_red : solver_safety_wit_35_red.
Axiom proof_of_solver_safety_wit_36_yellow : solver_safety_wit_36_yellow.
Axiom proof_of_solver_safety_wit_37_yellow : solver_safety_wit_37_yellow.
Axiom proof_of_solver_safety_wit_38_yellow : solver_safety_wit_38_yellow.
Axiom proof_of_solver_safety_wit_39_yellow : solver_safety_wit_39_yellow.
Axiom proof_of_solver_safety_wit_40_red : solver_safety_wit_40_red.
Axiom proof_of_solver_safety_wit_41_red : solver_safety_wit_41_red.
Axiom proof_of_solver_safety_wit_42_yellow : solver_safety_wit_42_yellow.
Axiom proof_of_solver_safety_wit_43_yellow : solver_safety_wit_43_yellow.
Axiom proof_of_solver_safety_wit_44_red : solver_safety_wit_44_red.
Axiom proof_of_solver_safety_wit_45_red : solver_safety_wit_45_red.
Axiom proof_of_solver_safety_wit_46_red : solver_safety_wit_46_red.
Axiom proof_of_solver_safety_wit_47_red : solver_safety_wit_47_red.
Axiom proof_of_solver_safety_wit_48_yellow : solver_safety_wit_48_yellow.
Axiom proof_of_solver_safety_wit_49_yellow : solver_safety_wit_49_yellow.
Axiom proof_of_solver_safety_wit_50_red : solver_safety_wit_50_red.
Axiom proof_of_solver_safety_wit_51_red : solver_safety_wit_51_red.
Axiom proof_of_solver_safety_wit_52_yellow : solver_safety_wit_52_yellow.
Axiom proof_of_solver_safety_wit_53_yellow : solver_safety_wit_53_yellow.
Axiom proof_of_solver_safety_wit_54_red : solver_safety_wit_54_red.
Axiom proof_of_solver_safety_wit_55_red : solver_safety_wit_55_red.
Axiom proof_of_solver_safety_wit_56_yellow : solver_safety_wit_56_yellow.
Axiom proof_of_solver_safety_wit_57_yellow : solver_safety_wit_57_yellow.
Axiom proof_of_solver_entail_wit_1_red : solver_entail_wit_1_red.
Axiom proof_of_solver_entail_wit_2_yellow : solver_entail_wit_2_yellow.
Axiom proof_of_solver_entail_wit_3_red : solver_entail_wit_3_red.
Axiom proof_of_solver_entail_wit_4_yellow : solver_entail_wit_4_yellow.
Axiom proof_of_solver_entail_wit_5_1_red : solver_entail_wit_5_1_red.
Axiom proof_of_solver_entail_wit_5_2_red : solver_entail_wit_5_2_red.
Axiom proof_of_solver_entail_wit_5_3_red : solver_entail_wit_5_3_red.
Axiom proof_of_solver_entail_wit_5_4_red : solver_entail_wit_5_4_red.
Axiom proof_of_solver_entail_wit_5_5_red : solver_entail_wit_5_5_red.
Axiom proof_of_solver_entail_wit_5_6_red : solver_entail_wit_5_6_red.
Axiom proof_of_solver_entail_wit_6_1_yellow : solver_entail_wit_6_1_yellow.
Axiom proof_of_solver_entail_wit_6_2_yellow : solver_entail_wit_6_2_yellow.
Axiom proof_of_solver_entail_wit_6_3_yellow : solver_entail_wit_6_3_yellow.
Axiom proof_of_solver_entail_wit_6_4_yellow : solver_entail_wit_6_4_yellow.
Axiom proof_of_solver_entail_wit_6_5_yellow : solver_entail_wit_6_5_yellow.
Axiom proof_of_solver_entail_wit_6_6_yellow : solver_entail_wit_6_6_yellow.
Axiom proof_of_solver_return_wit_1_red : solver_return_wit_1_red.
Axiom proof_of_solver_return_wit_2_yellow : solver_return_wit_2_yellow.
Axiom proof_of_solver_return_wit_3_green : solver_return_wit_3_green.
Axiom proof_of_solver_partial_solve_wit_1_red : solver_partial_solve_wit_1_red.
Axiom proof_of_solver_partial_solve_wit_2_yellow : solver_partial_solve_wit_2_yellow.

End VC_Correct.
