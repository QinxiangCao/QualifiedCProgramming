From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_c_program.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P059_1468J_road_reform_c_program_spec.
Import P059_1468J_road_reform_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P059_1468J_road_reform_lib.
Local Open Scope sac_scope.

(*----- Function cmp_edge -----*)

Definition cmp_edge_safety_wit_1 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((( &( "b" ) )) # Int64  |-> (ztriple_3 (right)))
  **  ((( &( "a" ) )) # Int64  |-> (ztriple_3 (left)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_edge_safety_wit_2 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((( &( "b" ) )) # Int64  |-> (ztriple_3 (right)))
  **  ((( &( "a" ) )) # Int64  |-> (ztriple_3 (left)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_edge_safety_wit_3 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((( &( "b" ) )) # Int64  |-> (ztriple_3 (right)))
  **  ((( &( "a" ) )) # Int64  |-> (ztriple_3 (left)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_edge_safety_wit_4 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((( &( "b" ) )) # Int64  |-> (ztriple_3 (right)))
  **  ((( &( "a" ) )) # Int64  |-> (ztriple_3 (left)))
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ False ”
.

Definition cmp_edge_entail_wit_1 :=
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z) ,
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
|--
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
) \/
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z) ,
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
|--
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
).

Definition cmp_edge_entail_wit_1_split_goal_spatial :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z) ,
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
|--
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
.

Definition cmp_edge_return_wit_1 :=
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 0 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
) \/
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 0 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
).

Definition cmp_edge_return_wit_1_split_goal_1 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 0 ) ) ”
.

Definition cmp_edge_return_wit_1_split_goal_spatial :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
.

Definition cmp_edge_return_wit_2 :=
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 1 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
) \/
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 1 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
).

Definition cmp_edge_return_wit_2_split_goal_1 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (0 - 1 ) ) ”
.

Definition cmp_edge_return_wit_2_split_goal_spatial :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) < (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) <= (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
.

Definition cmp_edge_return_wit_3 :=
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH2 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (1 - 0 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
) \/
(
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (1 - 0 ) ) ”
  &&  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
).

Definition cmp_edge_return_wit_3_split_goal_1 :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  “ (RoadCompareResult left right (1 - 0 ) ) ”
.

Definition cmp_edge_return_wit_3_split_goal_spatial :=
forall (left: ((Z * Z) * Z)) (right: ((Z * Z) * Z)) (x: Z) (y: Z)  (PreH1 : ((ztriple_3 (right)) <= INT64_MAX)) (PreH2 : ((ztriple_3 (left)) <= INT64_MAX)) (PreH3 : ((ztriple_3 (right)) >= INT64_MIN)) (PreH4 : ((ztriple_3 (left)) >= INT64_MIN)) (PreH5 : (((ztriple_2 (right)) - 1 ) <= INT_MAX)) (PreH6 : (((ztriple_1 (right)) - 1 ) <= INT_MAX)) (PreH7 : (((ztriple_2 (left)) - 1 ) <= INT_MAX)) (PreH8 : (((ztriple_1 (left)) - 1 ) <= INT_MAX)) (PreH9 : (((ztriple_2 (right)) - 1 ) >= INT_MIN)) (PreH10 : (((ztriple_1 (right)) - 1 ) >= INT_MIN)) (PreH11 : (((ztriple_2 (left)) - 1 ) >= INT_MIN)) (PreH12 : (((ztriple_1 (left)) - 1 ) >= INT_MIN)) (PreH13 : ((ztriple_3 (left)) >= (ztriple_3 (right)))) (PreH14 : ((ztriple_3 (left)) > (ztriple_3 (right)))),
  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (left)) - 1 ))
  **  ((&(((RE_const (x) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (left)))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 (right)) - 1 ))
  **  ((&(((RE_const (y) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 (right)))
|--
  (EdgeArray.full x 1 ((@cons ((Z * Z) * Z)) (left) ((@nil ((Z * Z) * Z)))) )
  **  (EdgeArray.full y 1 ((@cons ((Z * Z) * Z)) (right) ((@nil ((Z * Z) * Z)))) )
.

(*----- Function find -----*)

Definition find_entail_wit_1 :=
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Z) (parents)) = n)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents 0)) /\ ((Znth i parents 0) < n)))) (PreH5 : (DSUState n roads chosen parents )),
  (IntArray.full p n parents )
|--
  EX (current_parents: (@list Z)) ,
  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x current_parents ) ”
  &&  (IntArray.full p n current_parents )
) \/
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Z) (parents)) = n)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents 0)) /\ ((Znth i parents 0) < n)))) (PreH5 : (DSUState n roads chosen parents )),
  TT && emp 
|--
  “ (FindProgress n roads chosen x x parents ) ”
  &&  “ (DSURootsPreserved parents parents ) ”
  &&  emp
).

Definition find_entail_wit_1_split_goal_1 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Z) (parents)) = n)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents 0)) /\ ((Znth i parents 0) < n)))) (PreH5 : (DSUState n roads chosen parents )),
  (FindProgress n roads chosen x x parents )
.

Definition find_entail_wit_1_split_goal_2 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z)  (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (((@Zlength Z) (parents)) = n)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents 0)) /\ ((Znth i parents 0) < n)))) (PreH5 : (DSUState n roads chosen parents )),
  (DSURootsPreserved parents parents )
.

Definition find_entail_wit_2 :=
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) )
|--
  EX (current_parents_2: (@list Z)) ,
  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0)) ”
  &&  “ ((Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) < n) ”
  &&  “ (((@Zlength Z) (current_parents_2)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents_2 0)) /\ ((Znth i current_parents_2 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents_2 ) ”
  &&  “ (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) current_parents_2 ) ”
  &&  (IntArray.full p n current_parents_2 )
) \/
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  TT && emp 
|--
  “ (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) ) ”
  &&  “ (DSURootsPreserved parents ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0)) /\ ((Znth i ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) < n))) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)))) = n) ”
  &&  “ ((Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) < n) ”
  &&  “ (0 <= (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0)) ”
  &&  emp
).

Definition find_entail_wit_2_split_goal_1 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (FindProgress n roads chosen x (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) )
.

Definition find_entail_wit_2_split_goal_2 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (DSURootsPreserved parents ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) )
.

Definition find_entail_wit_2_split_goal_3 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0)) /\ ((Znth i ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) < n)))
.

Definition find_entail_wit_2_split_goal_4 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (((@Zlength Z) (((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)))) = n)
.

Definition find_entail_wit_2_split_goal_5 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  ((Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0) < n)
.

Definition find_entail_wit_2_split_goal_6 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (0 <= (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0))
.

Definition find_return_wit_1 :=
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) = x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n current_parents )
|--
  EX (parents_after: (@list Z)) ,
  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (parents_after)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i parents_after 0)) /\ ((Znth i parents_after 0) < n))) ”
  &&  “ (DSURootsPreserved parents parents_after ) ”
  &&  “ (DSUFindResult n roads chosen parents parents_after x x_2 ) ”
  &&  (IntArray.full p n parents_after )
) \/
(
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) = x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  TT && emp 
|--
  “ (DSUFindResult n roads chosen parents current_parents x x_2 ) ”
  &&  emp
).

Definition find_return_wit_1_split_goal_1 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) = x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (DSUFindResult n roads chosen parents current_parents x x_2 )
.

Definition find_partial_solve_wit_1 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : (0 <= x)) (PreH2 : (x < n)) (PreH3 : (0 <= x_2)) (PreH4 : (x_2 < n)) (PreH5 : (((@Zlength Z) (current_parents)) = n)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH7 : (DSUState n roads chosen parents )) (PreH8 : (DSURootsPreserved parents current_parents )) (PreH9 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n current_parents )
|--
  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x_2 current_parents ) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int  |-> (Znth x_2 current_parents 0))
  **  (IntArray.missing_i p x_2 0 n current_parents )
.

Definition find_partial_solve_wit_2 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n current_parents )
|--
  “ ((Znth x_2 current_parents 0) <> x_2) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x_2 current_parents ) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int  |-> (Znth x_2 current_parents 0))
  **  (IntArray.missing_i p x_2 0 n current_parents )
.

Definition find_partial_solve_wit_3 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n current_parents )
|--
  “ ((Znth x_2 current_parents 0) <> x_2) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x_2 current_parents ) ”
  &&  (((p + ((Znth x_2 current_parents 0) * sizeof(INT)))) # Int  |-> (Znth (Znth x_2 current_parents 0) current_parents 0))
  **  (IntArray.missing_i p (Znth x_2 current_parents 0) 0 n current_parents )
.

Definition find_partial_solve_wit_4 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n current_parents )
|--
  “ ((Znth x_2 current_parents 0) <> x_2) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x_2 current_parents ) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i p x_2 0 n current_parents )
.

Definition find_partial_solve_wit_5 :=
forall (n: Z) (roads: (@list ((Z * Z) * Z))) (chosen: (@list Z)) (parents: (@list Z)) (p: Z) (x: Z) (current_parents: (@list Z)) (x_2: Z)  (PreH1 : ((Znth x_2 current_parents 0) <> x_2)) (PreH2 : (0 <= x)) (PreH3 : (x < n)) (PreH4 : (0 <= x_2)) (PreH5 : (x_2 < n)) (PreH6 : (((@Zlength Z) (current_parents)) = n)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n)))) (PreH8 : (DSUState n roads chosen parents )) (PreH9 : (DSURootsPreserved parents current_parents )) (PreH10 : (FindProgress n roads chosen x x_2 current_parents )),
  (IntArray.full p n ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) )
|--
  “ ((Znth x_2 current_parents 0) <> x_2) ”
  &&  “ (0 <= x) ”
  &&  “ (x < n) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 < n) ”
  &&  “ (((@Zlength Z) (current_parents)) = n) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i current_parents 0)) /\ ((Znth i current_parents 0) < n))) ”
  &&  “ (DSUState n roads chosen parents ) ”
  &&  “ (DSURootsPreserved parents current_parents ) ”
  &&  “ (FindProgress n roads chosen x x_2 current_parents ) ”
  &&  (((p + (x_2 * sizeof(INT)))) # Int  |-> (Znth x_2 ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) 0))
  **  (IntArray.missing_i p x_2 0 n ((@replace_Znth Z) (x_2) ((Znth (Znth x_2 current_parents 0) current_parents 0)) (current_parents)) )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "closest" ) )) # Int64  |->_)
  **  (EdgeArray.undef_full retval m )
  **  ((( &( "e" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ ((Z.shiftl 1 62) <= ((2^63) - 1 )) ”
  &&  “ ((-(2^63)) <= (Z.shiftl 1 62)) ”
  &&  “ (0 <= 1) ”
  &&  “ (62 <= 63) ”
  &&  “ (0 <= 62) ”
.

Definition solver_safety_wit_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "closest" ) )) # Int64  |->_)
  **  (EdgeArray.undef_full retval m )
  **  ((( &( "e" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (1 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "closest" ) )) # Int64  |->_)
  **  (EdgeArray.undef_full retval m )
  **  ((( &( "e" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (62 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 62) ”
.

Definition solver_safety_wit_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "closest" ) )) # Int64  |-> (Z.shiftl 1 62))
  **  (EdgeArray.undef_full retval m )
  **  ((( &( "e" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (((ztriple_3 ((Znth i roads inhabitant))) - k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((ztriple_3 ((Znth i roads inhabitant))) - k )) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (((ztriple_3 ((Znth i roads inhabitant))) - k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((ztriple_3 ((Znth i roads inhabitant))) - k )) ”
).

Definition solver_safety_wit_5_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (((ztriple_3 ((Znth i roads inhabitant))) - k ) <= INT64_MAX) ”
.

Definition solver_safety_wit_5_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((INT64_MIN) <= ((ztriple_3 ((Znth i roads inhabitant))) - k )) ”
.

Definition solver_safety_wit_6 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((k - (ztriple_3 ((Znth i roads inhabitant))) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - (ztriple_3 ((Znth i roads inhabitant))) )) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((k - (ztriple_3 ((Znth i roads inhabitant))) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (k - (ztriple_3 ((Znth i roads inhabitant))) )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((k - (ztriple_3 ((Znth i roads inhabitant))) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= i)) (PreH5 : (i < m)) (PreH6 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "d" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((INT64_MIN) <= (k - (ztriple_3 ((Znth i roads inhabitant))) )) ”
.

Definition solver_safety_wit_7 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> ((ztriple_3 ((Znth i roads inhabitant))) - k ))
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> ((ztriple_3 ((Znth i roads inhabitant))) - k ))
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> (k - (ztriple_3 ((Znth i roads inhabitant))) ))
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> (k - (ztriple_3 ((Znth i roads inhabitant))) ))
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (RoadSortResult roads sorted sorted_raw order )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest )),
(  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "p" ) )) # Ptr  |-> retval)
  **  (EdgeArray.full e m sorted )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
&&
(FnPtrSpec.cmp_edge.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_16 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (IntArray.full p (i + 1 ) ((@app Z) (initialized_parents) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg p (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_17 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (IntArray.full p (i + 1 ) ((@app Z) (initialized_parents) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg p (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (0 <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest )) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH11 : (((@Zlength Z) (initialized_parents)) = n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents 0) = j) /\ (0 <= (Znth j initialized_parents 0))) /\ ((Znth j initialized_parents 0) < n)))) (PreH13 : (DSUState n roads (@nil Z) initialized_parents )),
  ((( &( "sum" ) )) # Int64  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n initialized_parents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_19 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (0 <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest )) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH11 : (((@Zlength Z) (initialized_parents)) = n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents 0) = j) /\ (0 <= (Znth j initialized_parents 0))) /\ ((Znth j initialized_parents 0) < n)))) (PreH13 : (DSUState n roads (@nil Z) initialized_parents )),
  ((( &( "used" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n initialized_parents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (0 <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest )) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH11 : (((@Zlength Z) (initialized_parents)) = n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents 0) = j) /\ (0 <= (Znth j initialized_parents 0))) /\ ((Znth j initialized_parents 0) < n)))) (PreH13 : (DSUState n roads (@nil Z) initialized_parents )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "used" ) )) # Int  |-> 0)
  **  ((( &( "sum" ) )) # Int64  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n initialized_parents )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= used)) (PreH12 : (used <= (n - 1 ))) (PreH13 : (0 <= sum)) (PreH14 : (sum <= (200000 * 1000000000 ))) (PreH15 : (0 <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Z) (parent)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH20 : (ClosestRoadPrefix k roads m closest )) (PreH21 : (DSUState n roads selected parent )) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition solver_safety_wit_22 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= used)) (PreH12 : (used <= (n - 1 ))) (PreH13 : (0 <= sum)) (PreH14 : (sum <= (200000 * 1000000000 ))) (PreH15 : (0 <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Z) (parent)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH20 : (ClosestRoadPrefix k roads m closest )) (PreH21 : (DSUState n roads selected parent )) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_23 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((used + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (used + 1 )) ”
.

Definition solver_safety_wit_24 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_25 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) )) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) )) ”
).

Definition solver_safety_wit_25_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_25_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((INT64_MIN) <= (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) )) ”
.

Definition solver_safety_wit_26 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "b" ) )) # Int  |-> retval_2)
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k )) ”
.

Definition solver_safety_wit_27 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ))
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_28 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ))
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_29 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_30 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> (used + 1 ))
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_31 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval = retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n parents_after_2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_32 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval = retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n parents_after_2 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_33 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (sum <> 0)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1 ))) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (200000 * 1000000000 ))) (PreH9 : (0 <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Z) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH13 : (RoadEncoding sorted_roads sorted_raw )) (PreH14 : (ClosestRoadPrefix k roads m closest )) (PreH15 : (DSUState n roads selected parent )) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH17 : (sum = 0)) (PreH18 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ False ”
.

Definition solver_safety_wit_34 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (sum = 0)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1 ))) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (200000 * 1000000000 ))) (PreH9 : (0 <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Z) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH13 : (RoadEncoding sorted_roads sorted_raw )) (PreH14 : (ClosestRoadPrefix k roads m closest )) (PreH15 : (DSUState n roads selected parent )) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH17 : (sum <> 0)) (PreH18 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ False ”
.

Definition solver_entail_wit_1 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  (EdgeArray.undef_full retval m )
  **  (EdgeArray.full input m roads )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= (Z.shiftl 1 62)) ”
  &&  “ (ClosestRoadPrefix k roads 0 (Z.shiftl 1 62) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full retval 0 ((@sublist ((Z * Z) * Z)) (0) (0) (roads)) )
  **  (EdgeArray.undef_full (retval + (0 * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - 0 ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  (EdgeArray.undef_full retval m )
  **  (EdgeArray.full input m roads )
|--
  “ (ClosestRoadPrefix k roads 0 (Z.shiftl 1 62) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full retval 0 ((@sublist ((Z * Z) * Z)) (0) (0) (roads)) )
  **  (EdgeArray.undef_full (retval + (0 * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - 0 ) )
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  (EdgeArray.undef_full retval m )
  **  (EdgeArray.full input m roads )
|--
  “ (ClosestRoadPrefix k roads 0 (Z.shiftl 1 62) ) ”
.

Definition solver_entail_wit_1_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (retval: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> 0)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (EdgeAllocationFits m )) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH9 : (Pre n k roads )) (PreH10 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  (EdgeArray.undef_full retval m )
  **  (EdgeArray.full input m roads )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full retval 0 ((@sublist ((Z * Z) * Z)) (0) (0) (roads)) )
  **  (EdgeArray.undef_full (retval + (0 * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - 0 ) )
.

Definition solver_entail_wit_2 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (ClosestRoadPrefix k roads i closest ) ”
  &&  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |->_)
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |->_)
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |->_)
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  EX (x: Z)  (x_2: Z)  (x_3: Z) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (ClosestRoadPrefix k roads i closest ) ”
  &&  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> x_3)
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> x_2)
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> x)
  **  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
).

Definition solver_entail_wit_3_1 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= ((ztriple_3 ((Znth i roads inhabitant))) - k )) ”
  &&  “ (ClosestRoadPrefix k roads (i + 1 ) ((ztriple_3 ((Znth i roads inhabitant))) - k ) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) ((ztriple_3 ((Znth i roads inhabitant))) - k ) ) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) ((ztriple_3 ((Znth i roads inhabitant))) - k ) ) ”
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((n - 1 ) <= m) ”
.

Definition solver_entail_wit_3_1_split_goal_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (k <= 1000000000) ”
.

Definition solver_entail_wit_3_1_split_goal_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= k) ”
.

Definition solver_entail_wit_3_1_split_goal_5 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (n <= 200000) ”
.

Definition solver_entail_wit_3_1_split_goal_6 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
.

Definition solver_entail_wit_3_1_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
.

Definition solver_entail_wit_3_2 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= (k - (ztriple_3 ((Znth i roads inhabitant))) )) ”
  &&  “ (ClosestRoadPrefix k roads (i + 1 ) (k - (ztriple_3 ((Znth i roads inhabitant))) ) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) (k - (ztriple_3 ((Znth i roads inhabitant))) ) ) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) (k - (ztriple_3 ((Znth i roads inhabitant))) ) ) ”
.

Definition solver_entail_wit_3_2_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((n - 1 ) <= m) ”
.

Definition solver_entail_wit_3_2_split_goal_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (k <= 1000000000) ”
.

Definition solver_entail_wit_3_2_split_goal_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= k) ”
.

Definition solver_entail_wit_3_2_split_goal_5 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (n <= 200000) ”
.

Definition solver_entail_wit_3_2_split_goal_6 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
.

Definition solver_entail_wit_3_2_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) < closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
.

Definition solver_entail_wit_3_3 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= closest) ”
  &&  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
  &&  “ (0 <= closest) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
).

Definition solver_entail_wit_3_3_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
.

Definition solver_entail_wit_3_3_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (0 <= closest) ”
.

Definition solver_entail_wit_3_3_split_goal_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((n - 1 ) <= m) ”
.

Definition solver_entail_wit_3_3_split_goal_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (k <= 1000000000) ”
.

Definition solver_entail_wit_3_3_split_goal_5 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= k) ”
.

Definition solver_entail_wit_3_3_split_goal_6 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (n <= 200000) ”
.

Definition solver_entail_wit_3_3_split_goal_7 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
.

Definition solver_entail_wit_3_3_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (((ztriple_3 ((Znth i roads inhabitant))) - k ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) > k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
.

Definition solver_entail_wit_3_4 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH3 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH4 : (Pre n k roads )) (PreH5 : (0 <= i)) (PreH6 : (i < m)) (PreH7 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= closest) ”
  &&  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
  &&  “ (0 <= closest) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (1 <= k) ”
  &&  “ (n <= 200000) ”
  &&  “ (2 <= n) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
).

Definition solver_entail_wit_3_4_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (ClosestRoadPrefix k roads (i + 1 ) closest ) ”
.

Definition solver_entail_wit_3_4_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (0 <= closest) ”
.

Definition solver_entail_wit_3_4_split_goal_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ ((n - 1 ) <= m) ”
.

Definition solver_entail_wit_3_4_split_goal_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (k <= 1000000000) ”
.

Definition solver_entail_wit_3_4_split_goal_5 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (1 <= k) ”
.

Definition solver_entail_wit_3_4_split_goal_6 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (n <= 200000) ”
.

Definition solver_entail_wit_3_4_split_goal_7 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  “ (2 <= n) ”
.

Definition solver_entail_wit_3_4_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((k - (ztriple_3 ((Znth i roads inhabitant))) ) >= closest)) (PreH8 : ((ztriple_3 ((Znth i roads inhabitant))) <= k)) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH10 : (Pre n k roads )) (PreH11 : (0 <= i)) (PreH12 : (i < m)) (PreH13 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.missing_i input i 0 m roads )
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((input + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i roads inhabitant))))
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) ((m - i ) - 1 ) )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e (i + 1 ) ((@sublist ((Z * Z) * Z)) (0) ((i + 1 )) (roads)) )
  **  (EdgeArray.undef_full (e + ((i + 1 ) * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - (i + 1 ) ) )
.

Definition solver_entail_wit_4 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m roads )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (closest <= 1000000000) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m roads )
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  “ (ClosestRoadPrefix k roads m closest ) ”
.

Definition solver_entail_wit_4_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  “ (closest <= 1000000000) ”
.

Definition solver_entail_wit_4_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (i: Z) (closest: Z) (e: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= closest)) (PreH12 : (ClosestRoadPrefix k roads i closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e i ((@sublist ((Z * Z) * Z)) (0) (i) (roads)) )
  **  (EdgeArray.undef_full (e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ))) (m - i ) )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m roads )
.

Definition solver_entail_wit_5 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (RoadSortResult roads sorted sorted_raw order )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest )),
(  (IntArray.undef_full retval n )
  **  (EdgeArray.full e m sorted )
  **  (EdgeArray.full input m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
  EX (sorted_roads: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (initialized_parents: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw_2 order_2 ) ”
  &&  “ (((@Zlength Z) (initialized_parents)) = 0) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j initialized_parents 0) = j)) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full retval 0 initialized_parents )
  **  (IntArray.undef_seg retval 0 n )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (closest: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (RoadSortResult roads sorted sorted_raw order )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest )),
(  TT && emp 
&&
(FnPtrSpec.cmp_edge.default))
|--
  “ forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j (@nil Z) 0) = j)) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition solver_entail_wit_5_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (closest: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (RoadSortResult roads sorted sorted_raw order )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest )),
  forall (j : Z), (((0 <= j) /\ (j < 0)) -> ((Znth j (@nil Z) 0) = j))
.

Definition solver_entail_wit_5_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (closest: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (RoadSortResult roads sorted sorted_raw order )) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= closest)) (PreH11 : (closest <= 1000000000)) (PreH12 : (ClosestRoadPrefix k roads m closest )),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition solver_entail_wit_6 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (IntArray.full p (i + 1 ) ((@app Z) (initialized_parents) (((@cons Z) (i) ((@nil Z))))) )
  **  (IntArray.undef_seg p (i + 1 ) n )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (initialized_parents_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (((@Zlength Z) (initialized_parents_2)) = (i + 1 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < (i + 1 ))) -> ((Znth j initialized_parents_2 0) = j)) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p (i + 1 ) initialized_parents_2 )
  **  (IntArray.undef_seg p (i + 1 ) n )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < (((@Zlength Z) (initialized_parents)) + 1 ))) -> ((Znth j ((@app Z) (initialized_parents) (((@cons Z) (((@Zlength Z) (initialized_parents))) ((@nil Z))))) 0) = j)) ”
  &&  “ (((@Zlength Z) (((@app Z) (initialized_parents) (((@cons Z) (i) ((@nil Z))))))) = (i + 1 )) ”
  &&  emp
).

Definition solver_entail_wit_6_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  forall (j : Z), (((0 <= j) /\ (j < (((@Zlength Z) (initialized_parents)) + 1 ))) -> ((Znth j ((@app Z) (initialized_parents) (((@cons Z) (((@Zlength Z) (initialized_parents))) ((@nil Z))))) 0) = j))
.

Definition solver_entail_wit_6_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (((@Zlength Z) (((@app Z) (initialized_parents) (((@cons Z) (i) ((@nil Z))))))) = (i + 1 ))
.

Definition solver_entail_wit_7 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p i initialized_parents )
  **  (IntArray.undef_seg p i n )
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (initialized_parents_2: (@list Z)) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (((@Zlength Z) (initialized_parents_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents_2 0) = j) /\ (0 <= (Znth j initialized_parents_2 0))) /\ ((Znth j initialized_parents_2 0) < n))) ”
  &&  “ (DSUState n roads (@nil Z) initialized_parents_2 ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n initialized_parents_2 )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p i initialized_parents )
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (initialized_parents_2: (@list Z)) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (((@Zlength Z) (initialized_parents_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents_2 0) = j) /\ (0 <= (Znth j initialized_parents_2 0))) /\ ((Znth j initialized_parents_2 0) < n))) ”
  &&  “ (DSUState n roads (@nil Z) initialized_parents_2 ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n initialized_parents_2 )
).

Definition solver_entail_wit_8 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (0 <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest )) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH11 : (((@Zlength Z) (initialized_parents)) = n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents 0) = j) /\ (0 <= (Znth j initialized_parents 0))) /\ ((Znth j initialized_parents 0) < n)))) (PreH13 : (DSUState n roads (@nil Z) initialized_parents )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n initialized_parents )
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (parent: (@list Z))  (selected: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 0 selected 0 0 ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n parent )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (closest: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (0 <= closest)) (PreH8 : (closest <= 1000000000)) (PreH9 : (ClosestRoadPrefix k roads m closest )) (PreH10 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH11 : (((@Zlength Z) (initialized_parents)) = n)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((((Znth j initialized_parents 0) = j) /\ (0 <= (Znth j initialized_parents 0))) /\ ((Znth j initialized_parents 0) < n)))) (PreH13 : (DSUState n roads (@nil Z) initialized_parents )),
  TT && emp 
|--
  EX (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (selected: (@list Z)) ,
  “ ((((@Zlength Z) (initialized_parents)) - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (((@Zlength Z) (initialized_parents)) - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (200000 * 1000000000 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (initialized_parents)))) -> ((0 <= (Znth j initialized_parents 0)) /\ ((Znth j initialized_parents 0) < ((@Zlength Z) (initialized_parents))))) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw_2 order_2 ) ”
  &&  “ (DSUState ((@Zlength Z) (initialized_parents)) roads selected initialized_parents ) ”
  &&  “ (KruskalPrefixState ((@Zlength Z) (initialized_parents)) k roads sorted_roads order_2 0 selected 0 0 ) ”
  &&  emp
).

Definition solver_entail_wit_9 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
|--
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= used) ”
  &&  “ (used < (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  (IntArray.full p n parent )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
.

Definition solver_entail_wit_9_split_goal_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
.

Definition solver_entail_wit_9_split_goal_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
.

Definition solver_entail_wit_9_split_goal_spatial :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (used < (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
|--
  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
.

Definition solver_entail_wit_10_1 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (parent_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) )) ”
  &&  “ ((sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent_2 0)) /\ ((Znth j parent_2 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 parent_2 ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 (used + 1 ) (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n parent_2 )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) > k)) (PreH8 : (retval <> retval_2)) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < n)) (PreH11 : (((@Zlength Z) (parents_after_2)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH13 : (DSURootsPreserved parents_after parents_after_2 )) (PreH14 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH15 : (0 <= retval)) (PreH16 : (retval < n)) (PreH17 : (((@Zlength Z) (parents_after)) = n)) (PreH18 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH19 : (DSURootsPreserved parent parents_after )) (PreH20 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (1 <= k)) (PreH24 : (k <= 1000000000)) (PreH25 : (Pre n k roads )) (PreH26 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH27 : ((n - 1 ) <= m)) (PreH28 : (0 <= i)) (PreH29 : (i < m)) (PreH30 : (0 <= used)) (PreH31 : (used < (n - 1 ))) (PreH32 : (0 <= sum)) (PreH33 : (sum <= (200000 * 1000000000 ))) (PreH34 : (0 <= closest)) (PreH35 : (closest <= 1000000000)) (PreH36 : (((@Zlength Z) (parent)) = n)) (PreH37 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH38 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH39 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH40 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH41 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH42 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH43 : (ClosestRoadPrefix k roads m closest )) (PreH44 : (DSUState n roads selected parent )) (PreH45 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) )) ”
  &&  “ ((sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (retval) (retval_2) (parents_after_2)))) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) 0)) /\ ((Znth j ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 (used + 1 ) (sum + ((ztriple_3 ((Znth i sorted_roads inhabitant))) - k ) ) ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
).

Definition solver_entail_wit_10_2 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= k)) (PreH2 : (retval <> retval_2)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 < n)) (PreH5 : (((@Zlength Z) (parents_after_2)) = n)) (PreH6 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH7 : (DSURootsPreserved parents_after parents_after_2 )) (PreH8 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH9 : (0 <= retval)) (PreH10 : (retval < n)) (PreH11 : (((@Zlength Z) (parents_after)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH13 : (DSURootsPreserved parent parents_after )) (PreH14 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH15 : (2 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (1 <= k)) (PreH18 : (k <= 1000000000)) (PreH19 : (Pre n k roads )) (PreH20 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH21 : ((n - 1 ) <= m)) (PreH22 : (0 <= i)) (PreH23 : (i < m)) (PreH24 : (0 <= used)) (PreH25 : (used < (n - 1 ))) (PreH26 : (0 <= sum)) (PreH27 : (sum <= (200000 * 1000000000 ))) (PreH28 : (0 <= closest)) (PreH29 : (closest <= 1000000000)) (PreH30 : (((@Zlength Z) (parent)) = n)) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH32 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH33 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH34 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH35 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH36 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH37 : (ClosestRoadPrefix k roads m closest )) (PreH38 : (DSUState n roads selected parent )) (PreH39 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (parent_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent_2 0)) /\ ((Znth j parent_2 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 parent_2 ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 (used + 1 ) sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n parent_2 )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= k)) (PreH8 : (retval <> retval_2)) (PreH9 : (0 <= retval_2)) (PreH10 : (retval_2 < n)) (PreH11 : (((@Zlength Z) (parents_after_2)) = n)) (PreH12 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH13 : (DSURootsPreserved parents_after parents_after_2 )) (PreH14 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH15 : (0 <= retval)) (PreH16 : (retval < n)) (PreH17 : (((@Zlength Z) (parents_after)) = n)) (PreH18 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH19 : (DSURootsPreserved parent parents_after )) (PreH20 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH21 : (2 <= n)) (PreH22 : (n <= 200000)) (PreH23 : (1 <= k)) (PreH24 : (k <= 1000000000)) (PreH25 : (Pre n k roads )) (PreH26 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH27 : ((n - 1 ) <= m)) (PreH28 : (0 <= i)) (PreH29 : (i < m)) (PreH30 : (0 <= used)) (PreH31 : (used < (n - 1 ))) (PreH32 : (0 <= sum)) (PreH33 : (sum <= (200000 * 1000000000 ))) (PreH34 : (0 <= closest)) (PreH35 : (closest <= 1000000000)) (PreH36 : (((@Zlength Z) (parent)) = n)) (PreH37 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH38 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH39 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH40 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH41 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH42 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH43 : (ClosestRoadPrefix k roads m closest )) (PreH44 : (DSUState n roads selected parent )) (PreH45 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= (used + 1 )) ”
  &&  “ ((used + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (retval) (retval_2) (parents_after_2)))) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) 0)) /\ ((Znth j ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 ((@replace_Znth Z) (retval) (retval_2) (parents_after_2)) ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 (used + 1 ) sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
).

Definition solver_entail_wit_10_3 :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval = retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n parents_after_2 )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (parent_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent_2 0)) /\ ((Znth j parent_2 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 parent_2 ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 used sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
  **  (IntArray.full p n parent_2 )
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= INT64_MAX)) (PreH2 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) >= INT64_MIN)) (PreH3 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH4 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH5 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH6 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH7 : (retval = retval_2)) (PreH8 : (0 <= retval_2)) (PreH9 : (retval_2 < n)) (PreH10 : (((@Zlength Z) (parents_after_2)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH12 : (DSURootsPreserved parents_after parents_after_2 )) (PreH13 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH14 : (0 <= retval)) (PreH15 : (retval < n)) (PreH16 : (((@Zlength Z) (parents_after)) = n)) (PreH17 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH18 : (DSURootsPreserved parent parents_after )) (PreH19 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH20 : (2 <= n)) (PreH21 : (n <= 200000)) (PreH22 : (1 <= k)) (PreH23 : (k <= 1000000000)) (PreH24 : (Pre n k roads )) (PreH25 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH26 : ((n - 1 ) <= m)) (PreH27 : (0 <= i)) (PreH28 : (i < m)) (PreH29 : (0 <= used)) (PreH30 : (used < (n - 1 ))) (PreH31 : (0 <= sum)) (PreH32 : (sum <= (200000 * 1000000000 ))) (PreH33 : (0 <= closest)) (PreH34 : (closest <= 1000000000)) (PreH35 : (((@Zlength Z) (parent)) = n)) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH37 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH38 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH39 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH40 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH41 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH42 : (ClosestRoadPrefix k roads m closest )) (PreH43 : (DSUState n roads selected parent )) (PreH44 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  EX (sorted_roads_2: (@list ((Z * Z) * Z)))  (sorted_raw_2: (@list Z))  (order_2: (@list Z))  (selected_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ (0 <= used) ”
  &&  “ (used <= (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parents_after_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parents_after_2 0)) /\ ((Znth j parents_after_2 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads_2 sorted_raw_2 order_2 ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected_2 parents_after_2 ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads_2 order_2 (i + 1 ) selected_2 used sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads_2 )
).

Definition solver_entail_wit_11_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : (0 <= used)) (PreH12 : (used <= (n - 1 ))) (PreH13 : (0 <= sum)) (PreH14 : (sum <= (200000 * 1000000000 ))) (PreH15 : (0 <= closest)) (PreH16 : (closest <= 1000000000)) (PreH17 : (((@Zlength Z) (parent)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH19 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH20 : (ClosestRoadPrefix k roads m closest )) (PreH21 : (DSUState n roads selected parent )) (PreH22 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
|--
  (EX (processed: Z) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum <> 0) ”
  &&  “ (Spec n k roads sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n ))
  ||
  (EX (processed: Z) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum = 0) ”
  &&  “ (Spec n k roads closest ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n ))
.

Definition solver_entail_wit_11_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (used >= (n - 1 ))) (PreH2 : (i < m)) (PreH3 : (2 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (1 <= k)) (PreH6 : (k <= 1000000000)) (PreH7 : (Pre n k roads )) (PreH8 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH9 : ((n - 1 ) <= m)) (PreH10 : (0 <= i)) (PreH11 : (i <= m)) (PreH12 : (0 <= used)) (PreH13 : (used <= (n - 1 ))) (PreH14 : (0 <= sum)) (PreH15 : (sum <= (200000 * 1000000000 ))) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (((@Zlength Z) (parent)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH20 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH21 : (ClosestRoadPrefix k roads m closest )) (PreH22 : (DSUState n roads selected parent )) (PreH23 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
|--
  (EX (processed: Z) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum <> 0) ”
  &&  “ (Spec n k roads sum ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n ))
  ||
  (EX (processed: Z) ,
  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum = 0) ”
  &&  “ (Spec n k roads closest ) ”
  &&  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n ))
.

Definition solver_return_wit_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z)  (PreH1 : (sum <> 0)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1 ))) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (200000 * 1000000000 ))) (PreH9 : (0 <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Z) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH13 : (RoadEncoding sorted_roads sorted_raw )) (PreH14 : (ClosestRoadPrefix k roads m closest )) (PreH15 : (DSUState n roads selected parent )) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH17 : (sum <> 0)) (PreH18 : (Spec n k roads sum )),
  (EdgeArray.full input m roads )
|--
  “ (Spec n k roads sum ) ”
  &&  (EdgeArray.full input m roads )
.

Definition solver_return_wit_2 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z)  (PreH1 : (sum = 0)) (PreH2 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH3 : (Pre n k roads )) (PreH4 : (0 <= processed)) (PreH5 : (processed <= m)) (PreH6 : (used = (n - 1 ))) (PreH7 : (0 <= sum)) (PreH8 : (sum <= (200000 * 1000000000 ))) (PreH9 : (0 <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (((@Zlength Z) (parent)) = n)) (PreH12 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH13 : (RoadEncoding sorted_roads sorted_raw )) (PreH14 : (ClosestRoadPrefix k roads m closest )) (PreH15 : (DSUState n roads selected parent )) (PreH16 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH17 : (sum = 0)) (PreH18 : (Spec n k roads closest )),
  (EdgeArray.full input m roads )
|--
  “ (Spec n k roads closest ) ”
  &&  (EdgeArray.full input m roads )
.

Definition solver_partial_solve_wit_1_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (EdgeAllocationFits m )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH8 : (Pre n k roads )) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "e" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) )) (32)) m ) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (EdgeAllocationFits m )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH14 : (Pre n k roads )) (PreH15 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "e" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) )) (32)) m ) ”
).

Definition solver_partial_solve_wit_1_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (m >= INT_MIN)) (PreH6 : (n >= INT_MIN)) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (EdgeAllocationFits m )) (PreH10 : (1 <= k)) (PreH11 : (k <= 1000000000)) (PreH12 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH13 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH14 : (Pre n k roads )) (PreH15 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  ((( &( "e" ) )) # Ptr  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  (EdgeArray.full input m roads )
|--
  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) )) (32)) m ) ”
.

Definition solver_partial_solve_wit_1_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (EdgeAllocationFits m )) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000)))) (PreH8 : (Pre n k roads )) (PreH9 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))),
  (EdgeArray.full input m roads )
|--
  “ (0 <= m) ”
  &&  “ (EdgeAllocationSize (unsigned_last_nbits ((m * sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) )) (32)) m ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (EdgeAllocationFits m ) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ ((n - 1 ) <= ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength ((Z * Z) * Z)) (roads)))) -> ((((((1 <= (ztriple_1 ((Znth i roads inhabitant)))) /\ ((ztriple_1 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_2 ((Znth i roads inhabitant))))) /\ ((ztriple_2 ((Znth i roads inhabitant))) <= n)) /\ (1 <= (ztriple_3 ((Znth i roads inhabitant))))) /\ ((ztriple_3 ((Znth i roads inhabitant))) <= 1000000000))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  (EdgeArray.full input m roads )
.

Definition solver_partial_solve_wit_1 := solver_partial_solve_wit_1_pure -> solver_partial_solve_wit_1_aux.

Definition solver_partial_solve_wit_2_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads )) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (ClosestRoadPrefix k roads m closest )),
(  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
  “ (EdgeAllocationSize sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) 1 ) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (closest >= INT64_MIN)) (PreH4 : (k >= INT64_MIN)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (Pre n k roads )) (PreH14 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH15 : ((n - 1 ) <= m)) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (ClosestRoadPrefix k roads m closest )),
(  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
  “ (EdgeAllocationSize sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) 1 ) ”
).

Definition solver_partial_solve_wit_2_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (closest >= INT64_MIN)) (PreH4 : (k >= INT64_MIN)) (PreH5 : (m <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= k)) (PreH12 : (k <= 1000000000)) (PreH13 : (Pre n k roads )) (PreH14 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH15 : ((n - 1 ) <= m)) (PreH16 : (0 <= closest)) (PreH17 : (closest <= 1000000000)) (PreH18 : (ClosestRoadPrefix k roads m closest )),
(  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
  “ (EdgeAllocationSize sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) 1 ) ”
.

Definition solver_partial_solve_wit_2_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z)  (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads )) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (ClosestRoadPrefix k roads m closest )),
(  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
(  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (EdgeAllocationSize sizeof( struct "anonymous P059_1468J_road_reform struct 1" ) 1 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  (EdgeArray.full e m roads )
  **  (EdgeArray.full input m roads )
&&
(FnPtrSpec.cmp_edge.default))
.

Definition solver_partial_solve_wit_2 := solver_partial_solve_wit_2_pure -> solver_partial_solve_wit_2_aux.

Definition solver_partial_solve_wit_3 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (closest: Z) (e: Z) (sorted: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z))  (PreH1 : (RoadSortResult roads sorted sorted_raw order )) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= closest)) (PreH10 : (closest <= 1000000000)) (PreH11 : (ClosestRoadPrefix k roads m closest )),
(  (EdgeArray.full e m sorted )
  **  (EdgeArray.full input m roads )
&&
(FnPtrSpec.cmp_edge.default))
|--
(  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT) ) = (n * sizeof(INT) )) ”
  &&  “ (RoadSortResult roads sorted sorted_raw order ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  (EdgeArray.full e m sorted )
  **  (EdgeArray.full input m roads )
&&
(FnPtrSpec.cmp_edge.default))
.

Definition solver_partial_solve_wit_4 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (initialized_parents: (@list Z)) (i: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre n k roads )) (PreH7 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH8 : ((n - 1 ) <= m)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (0 <= closest)) (PreH12 : (closest <= 1000000000)) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH15 : (((@Zlength Z) (initialized_parents)) = i)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j))),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p i initialized_parents )
  **  (IntArray.undef_seg p i n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (((@Zlength Z) (initialized_parents)) = i) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < i)) -> ((Znth j initialized_parents 0) = j)) ”
  &&  (((p + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg p (i + 1 ) n )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p i initialized_parents )
.

Definition solver_partial_solve_wit_5 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  `(Inhabited ((Z * Z) * Z)) (PreH1 : (2 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre n k roads )) (PreH6 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH7 : ((n - 1 ) <= m)) (PreH8 : (0 <= i)) (PreH9 : (i < m)) (PreH10 : (0 <= used)) (PreH11 : (used < (n - 1 ))) (PreH12 : (0 <= sum)) (PreH13 : (sum <= (200000 * 1000000000 ))) (PreH14 : (0 <= closest)) (PreH15 : (closest <= 1000000000)) (PreH16 : (((@Zlength Z) (parent)) = n)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH18 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH19 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH20 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH21 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH22 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH23 : (ClosestRoadPrefix k roads m closest )) (PreH24 : (DSUState n roads selected parent )) (PreH25 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  (IntArray.full p n parent )
|--
  “ (0 <= ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 )) ”
  &&  “ (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) < n) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parent 0)) /\ ((Znth i_2 parent 0) < n))) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= used) ”
  &&  “ (used < (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum ) ”
  &&  (IntArray.full p n parent )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
.

Definition solver_partial_solve_wit_6_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : (((@Zlength Z) (parents_after)) = n)) (PreH4 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH5 : (DSURootsPreserved parent parents_after )) (PreH6 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (Pre n k roads )) (PreH12 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH13 : ((n - 1 ) <= m)) (PreH14 : (0 <= i)) (PreH15 : (i < m)) (PreH16 : (0 <= used)) (PreH17 : (used < (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH24 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH25 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH26 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH27 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH28 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH29 : (ClosestRoadPrefix k roads m closest )) (PreH30 : (DSUState n roads selected parent )) (PreH31 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full p n parents_after )
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (DSUState n roads selected parents_after ) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= INT64_MAX)) (PreH2 : (closest <= INT64_MAX)) (PreH3 : (sum <= INT64_MAX)) (PreH4 : (k <= INT64_MAX)) (PreH5 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) >= INT64_MIN)) (PreH6 : (closest >= INT64_MIN)) (PreH7 : (sum >= INT64_MIN)) (PreH8 : (k >= INT64_MIN)) (PreH9 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH10 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH11 : (used <= INT_MAX)) (PreH12 : (i <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (retval <= INT_MAX)) (PreH16 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH17 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (m >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (0 <= retval)) (PreH24 : (retval < n)) (PreH25 : (((@Zlength Z) (parents_after)) = n)) (PreH26 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH27 : (DSURootsPreserved parent parents_after )) (PreH28 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH29 : (2 <= n)) (PreH30 : (n <= 200000)) (PreH31 : (1 <= k)) (PreH32 : (k <= 1000000000)) (PreH33 : (Pre n k roads )) (PreH34 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH35 : ((n - 1 ) <= m)) (PreH36 : (0 <= i)) (PreH37 : (i < m)) (PreH38 : (0 <= used)) (PreH39 : (used < (n - 1 ))) (PreH40 : (0 <= sum)) (PreH41 : (sum <= (200000 * 1000000000 ))) (PreH42 : (0 <= closest)) (PreH43 : (closest <= 1000000000)) (PreH44 : (((@Zlength Z) (parent)) = n)) (PreH45 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH46 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH47 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH48 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH49 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH50 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH51 : (ClosestRoadPrefix k roads m closest )) (PreH52 : (DSUState n roads selected parent )) (PreH53 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full p n parents_after )
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (DSUState n roads selected parents_after ) ”
).

Definition solver_partial_solve_wit_6_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) <= INT64_MAX)) (PreH2 : (closest <= INT64_MAX)) (PreH3 : (sum <= INT64_MAX)) (PreH4 : (k <= INT64_MAX)) (PreH5 : ((ztriple_3 ((Znth i sorted_roads inhabitant))) >= INT64_MIN)) (PreH6 : (closest >= INT64_MIN)) (PreH7 : (sum >= INT64_MIN)) (PreH8 : (k >= INT64_MIN)) (PreH9 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH10 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) <= INT_MAX)) (PreH11 : (used <= INT_MAX)) (PreH12 : (i <= INT_MAX)) (PreH13 : (m <= INT_MAX)) (PreH14 : (n <= INT_MAX)) (PreH15 : (retval <= INT_MAX)) (PreH16 : (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH17 : (((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) >= INT_MIN)) (PreH18 : (used >= INT_MIN)) (PreH19 : (i >= INT_MIN)) (PreH20 : (m >= INT_MIN)) (PreH21 : (n >= INT_MIN)) (PreH22 : (retval >= INT_MIN)) (PreH23 : (0 <= retval)) (PreH24 : (retval < n)) (PreH25 : (((@Zlength Z) (parents_after)) = n)) (PreH26 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH27 : (DSURootsPreserved parent parents_after )) (PreH28 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH29 : (2 <= n)) (PreH30 : (n <= 200000)) (PreH31 : (1 <= k)) (PreH32 : (k <= 1000000000)) (PreH33 : (Pre n k roads )) (PreH34 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH35 : ((n - 1 ) <= m)) (PreH36 : (0 <= i)) (PreH37 : (i < m)) (PreH38 : (0 <= used)) (PreH39 : (used < (n - 1 ))) (PreH40 : (0 <= sum)) (PreH41 : (sum <= (200000 * 1000000000 ))) (PreH42 : (0 <= closest)) (PreH43 : (closest <= 1000000000)) (PreH44 : (((@Zlength Z) (parent)) = n)) (PreH45 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH46 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH47 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH48 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH49 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH50 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH51 : (ClosestRoadPrefix k roads m closest )) (PreH52 : (DSUState n roads selected parent )) (PreH53 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  ((( &( "b" ) )) # Int  |->_)
  **  (IntArray.full p n parents_after )
  **  ((( &( "a" ) )) # Int  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
  **  ((( &( "p" ) )) # Ptr  |-> p)
|--
  “ (DSUState n roads selected parents_after ) ”
.

Definition solver_partial_solve_wit_6_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (0 <= retval)) (PreH2 : (retval < n)) (PreH3 : (((@Zlength Z) (parents_after)) = n)) (PreH4 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH5 : (DSURootsPreserved parent parents_after )) (PreH6 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH7 : (2 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= k)) (PreH10 : (k <= 1000000000)) (PreH11 : (Pre n k roads )) (PreH12 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH13 : ((n - 1 ) <= m)) (PreH14 : (0 <= i)) (PreH15 : (i < m)) (PreH16 : (0 <= used)) (PreH17 : (used < (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH24 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH25 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH26 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH27 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH28 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH29 : (ClosestRoadPrefix k roads m closest )) (PreH30 : (DSUState n roads selected parent )) (PreH31 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n parents_after )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  “ (0 <= ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 )) ”
  &&  “ (((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) < n) ”
  &&  “ (((@Zlength Z) (parents_after)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n))) ”
  &&  “ (DSUState n roads selected parents_after ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (((@Zlength Z) (parents_after)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n))) ”
  &&  “ (DSURootsPreserved parent parents_after ) ”
  &&  “ (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= used) ”
  &&  “ (used < (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum ) ”
  &&  (IntArray.full p n parents_after )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
.

Definition solver_partial_solve_wit_6 := solver_partial_solve_wit_6_pure -> solver_partial_solve_wit_6_aux.

Definition solver_partial_solve_wit_7 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (i: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z) (retval: Z) (parents_after: (@list Z)) (retval_2: Z) (parents_after_2: (@list Z))  `(Inhabited ((Z * Z) * Z)) (PreH1 : (retval <> retval_2)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 < n)) (PreH4 : (((@Zlength Z) (parents_after_2)) = n)) (PreH5 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n)))) (PreH6 : (DSURootsPreserved parents_after parents_after_2 )) (PreH7 : (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval < n)) (PreH10 : (((@Zlength Z) (parents_after)) = n)) (PreH11 : forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n)))) (PreH12 : (DSURootsPreserved parent parents_after )) (PreH13 : (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval )) (PreH14 : (2 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (1 <= k)) (PreH17 : (k <= 1000000000)) (PreH18 : (Pre n k roads )) (PreH19 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH20 : ((n - 1 ) <= m)) (PreH21 : (0 <= i)) (PreH22 : (i < m)) (PreH23 : (0 <= used)) (PreH24 : (used < (n - 1 ))) (PreH25 : (0 <= sum)) (PreH26 : (sum <= (200000 * 1000000000 ))) (PreH27 : (0 <= closest)) (PreH28 : (closest <= 1000000000)) (PreH29 : (((@Zlength Z) (parent)) = n)) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n)))) (PreH31 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH32 : (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant))))) (PreH33 : ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n)) (PreH34 : (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant))))) (PreH35 : ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n)) (PreH36 : (ClosestRoadPrefix k roads m closest )) (PreH37 : (DSUState n roads selected parent )) (PreH38 : (KruskalPrefixState n k roads sorted_roads order i selected used sum )),
  (IntArray.full p n parents_after_2 )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
|--
  “ (retval <> retval_2) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 < n) ”
  &&  “ (((@Zlength Z) (parents_after_2)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after_2 0)) /\ ((Znth i_2 parents_after_2 0) < n))) ”
  &&  “ (DSURootsPreserved parents_after parents_after_2 ) ”
  &&  “ (DSUFindResult n roads selected parents_after parents_after_2 ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < n) ”
  &&  “ (((@Zlength Z) (parents_after)) = n) ”
  &&  “ forall (i_2 : Z), (((0 <= i_2) /\ (i_2 < n)) -> ((0 <= (Znth i_2 parents_after 0)) /\ ((Znth i_2 parents_after 0) < n))) ”
  &&  “ (DSURootsPreserved parent parents_after ) ”
  &&  “ (DSUFindResult n roads selected parent parents_after ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ) retval ) ”
  &&  “ (2 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ ((n - 1 ) <= m) ”
  &&  “ (0 <= i) ”
  &&  “ (i < m) ”
  &&  “ (0 <= used) ”
  &&  “ (used < (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j parent 0)) /\ ((Znth j parent 0) < n))) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (1 <= (ztriple_1 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_1 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (1 <= (ztriple_2 ((Znth i sorted_roads inhabitant)))) ”
  &&  “ ((ztriple_2 ((Znth i sorted_roads inhabitant))) <= n) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order i selected used sum ) ”
  &&  (((p + (retval * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i p retval 0 n parents_after_2 )
  **  (EdgeArray.full input m roads )
  **  (EdgeArray.missing_i e i 0 m sorted_roads )
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "u")) # Int  |-> ((ztriple_1 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "v")) # Int  |-> ((ztriple_2 ((Znth i sorted_roads inhabitant))) - 1 ))
  **  ((&(((RE_const ((e + (i * sizeof( struct "anonymous P059_1468J_road_reform struct 1" )))) (FET_struct "anonymous P059_1468J_road_reform struct 1"))) ->ₛ "w")) # Int64  |-> (ztriple_3 ((Znth i sorted_roads inhabitant))))
.

Definition solver_partial_solve_wit_8_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum <> 0)) (PreH17 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum <> 0)) (PreH29 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
).

Definition solver_partial_solve_wit_8_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum <> 0)) (PreH29 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
.

Definition solver_partial_solve_wit_8_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum <> 0)) (PreH17 : (Spec n k roads sum )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
|--
  “ (0 <= m) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum <> 0) ”
  &&  “ (Spec n k roads sum ) ”
  &&  (EdgeArray.full e m sorted_roads )
  **  (EdgeArray.full input m roads )
  **  (IntArray.full p n parent )
.

Definition solver_partial_solve_wit_8 := solver_partial_solve_wit_8_pure -> solver_partial_solve_wit_8_aux.

Definition solver_partial_solve_wit_9_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum = 0)) (PreH17 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum = 0)) (PreH29 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
).

Definition solver_partial_solve_wit_9_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum = 0)) (PreH29 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  (EdgeArray.full e m sorted_roads )
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
.

Definition solver_partial_solve_wit_9_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum = 0)) (PreH17 : (Spec n k roads closest )),
  (EdgeArray.full input m roads )
  **  (EdgeArray.full e m sorted_roads )
  **  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
|--
  “ (0 <= m) ”
  &&  “ (((@Zlength ((Z * Z) * Z)) (sorted_roads)) = m) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum = 0) ”
  &&  “ (Spec n k roads closest ) ”
  &&  (EdgeArray.full e m sorted_roads )
  **  (EdgeArray.full input m roads )
  **  (IntArray.full p n parent )
.

Definition solver_partial_solve_wit_9 := solver_partial_solve_wit_9_pure -> solver_partial_solve_wit_9_aux.

Definition solver_partial_solve_wit_10_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum <> 0)) (PreH17 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum <> 0)) (PreH29 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
).

Definition solver_partial_solve_wit_10_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum <> 0)) (PreH29 : (Spec n k roads sum )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
.

Definition solver_partial_solve_wit_10_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum <> 0)) (PreH17 : (Spec n k roads sum )),
  (EdgeArray.full input m roads )
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum <> 0) ”
  &&  “ (Spec n k roads sum ) ”
  &&  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
  **  (EdgeArray.full input m roads )
.

Definition solver_partial_solve_wit_10 := solver_partial_solve_wit_10_pure -> solver_partial_solve_wit_10_aux.

Definition solver_partial_solve_wit_11_pure :=
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum = 0)) (PreH17 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
) \/
(
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum = 0)) (PreH29 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
).

Definition solver_partial_solve_wit_11_pure_split_goal_1 :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (e: Z) (p: Z)  (PreH1 : (closest <= INT64_MAX)) (PreH2 : (sum <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : (closest >= INT64_MIN)) (PreH5 : (sum >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (used <= INT_MAX)) (PreH8 : (m <= INT_MAX)) (PreH9 : (n <= INT_MAX)) (PreH10 : (used >= INT_MIN)) (PreH11 : (m >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH14 : (Pre n k roads )) (PreH15 : (0 <= processed)) (PreH16 : (processed <= m)) (PreH17 : (used = (n - 1 ))) (PreH18 : (0 <= sum)) (PreH19 : (sum <= (200000 * 1000000000 ))) (PreH20 : (0 <= closest)) (PreH21 : (closest <= 1000000000)) (PreH22 : (((@Zlength Z) (parent)) = n)) (PreH23 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH24 : (RoadEncoding sorted_roads sorted_raw )) (PreH25 : (ClosestRoadPrefix k roads m closest )) (PreH26 : (DSUState n roads selected parent )) (PreH27 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH28 : (sum = 0)) (PreH29 : (Spec n k roads closest )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "used" ) )) # Int  |-> used)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  ((( &( "closest" ) )) # Int64  |-> closest)
  **  (EdgeArray.full input m roads )
  **  ((( &( "e" ) )) # Ptr  |-> e)
  **  ((( &( "p" ) )) # Ptr  |-> p)
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
.

Definition solver_partial_solve_wit_11_aux :=
forall (roads: (@list ((Z * Z) * Z))) (n: Z) (m: Z) (k: Z) (input: Z) (sorted_roads: (@list ((Z * Z) * Z))) (sorted_raw: (@list Z)) (order: (@list Z)) (parent: (@list Z)) (selected: (@list Z)) (processed: Z) (used: Z) (sum: Z) (closest: Z) (p: Z)  (PreH1 : (m = ((@Zlength ((Z * Z) * Z)) (roads)))) (PreH2 : (Pre n k roads )) (PreH3 : (0 <= processed)) (PreH4 : (processed <= m)) (PreH5 : (used = (n - 1 ))) (PreH6 : (0 <= sum)) (PreH7 : (sum <= (200000 * 1000000000 ))) (PreH8 : (0 <= closest)) (PreH9 : (closest <= 1000000000)) (PreH10 : (((@Zlength Z) (parent)) = n)) (PreH11 : (RoadSortResult roads sorted_roads sorted_raw order )) (PreH12 : (RoadEncoding sorted_roads sorted_raw )) (PreH13 : (ClosestRoadPrefix k roads m closest )) (PreH14 : (DSUState n roads selected parent )) (PreH15 : (KruskalPrefixState n k roads sorted_roads order processed selected used sum )) (PreH16 : (sum = 0)) (PreH17 : (Spec n k roads closest )),
  (EdgeArray.full input m roads )
  **  (IntArray.full p n parent )
|--
  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (m = ((@Zlength ((Z * Z) * Z)) (roads))) ”
  &&  “ (Pre n k roads ) ”
  &&  “ (0 <= processed) ”
  &&  “ (processed <= m) ”
  &&  “ (used = (n - 1 )) ”
  &&  “ (0 <= sum) ”
  &&  “ (sum <= (200000 * 1000000000 )) ”
  &&  “ (0 <= closest) ”
  &&  “ (closest <= 1000000000) ”
  &&  “ (((@Zlength Z) (parent)) = n) ”
  &&  “ (RoadSortResult roads sorted_roads sorted_raw order ) ”
  &&  “ (RoadEncoding sorted_roads sorted_raw ) ”
  &&  “ (ClosestRoadPrefix k roads m closest ) ”
  &&  “ (DSUState n roads selected parent ) ”
  &&  “ (KruskalPrefixState n k roads sorted_roads order processed selected used sum ) ”
  &&  “ (sum = 0) ”
  &&  “ (Spec n k roads closest ) ”
  &&  (IntArray.full p n parent )
  **  (IntArray.undef_seg p n n )
  **  (EdgeArray.full input m roads )
.

Definition solver_partial_solve_wit_11 := solver_partial_solve_wit_11_pure -> solver_partial_solve_wit_11_aux.

Module Type VC_Correct.


Axiom proof_of_cmp_edge_safety_wit_1 : cmp_edge_safety_wit_1.
Axiom proof_of_cmp_edge_safety_wit_2 : cmp_edge_safety_wit_2.
Axiom proof_of_cmp_edge_safety_wit_3 : cmp_edge_safety_wit_3.
Axiom proof_of_cmp_edge_safety_wit_4 : cmp_edge_safety_wit_4.
Axiom proof_of_cmp_edge_entail_wit_1 : cmp_edge_entail_wit_1.
Axiom proof_of_cmp_edge_return_wit_1 : cmp_edge_return_wit_1.
Axiom proof_of_cmp_edge_return_wit_2 : cmp_edge_return_wit_2.
Axiom proof_of_cmp_edge_return_wit_3 : cmp_edge_return_wit_3.
Axiom proof_of_find_entail_wit_1 : find_entail_wit_1.
Axiom proof_of_find_entail_wit_2 : find_entail_wit_2.
Axiom proof_of_find_return_wit_1 : find_return_wit_1.
Axiom proof_of_find_partial_solve_wit_1 : find_partial_solve_wit_1.
Axiom proof_of_find_partial_solve_wit_2 : find_partial_solve_wit_2.
Axiom proof_of_find_partial_solve_wit_3 : find_partial_solve_wit_3.
Axiom proof_of_find_partial_solve_wit_4 : find_partial_solve_wit_4.
Axiom proof_of_find_partial_solve_wit_5 : find_partial_solve_wit_5.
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Axiom proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Axiom proof_of_solver_entail_wit_10_3 : solver_entail_wit_10_3.
Axiom proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Axiom proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6_pure : solver_partial_solve_wit_6_pure.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8_pure : solver_partial_solve_wit_8_pure.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9_pure : solver_partial_solve_wit_9_pure.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10_pure : solver_partial_solve_wit_10_pure.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.

End VC_Correct.
