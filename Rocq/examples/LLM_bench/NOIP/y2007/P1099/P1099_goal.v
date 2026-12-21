From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Import P1099_c_program.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1099 Require Import P1099_c_program_spec.
Import P1099_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1099.P1099_lib.
Local Open Scope sac_scope.

(*----- Function compute_tree_distances -----*)

Definition compute_tree_distances_safety_wit_1 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop))))  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (TreeEdgeTable node_count edges metric interior )) (PreH4 : (TreeMetric node_count metric )) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  ((( &( "via" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 edges )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compute_tree_distances_safety_wit_2 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z)  `(Inhabited (@list Z)) (PreH1 : (via < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via <= node_count)) (PreH6 : (TreeEdgeTable node_count edges metric interior )) (PreH7 : (TreeMetric node_count metric )) (PreH8 : (TreeDistanceProgress partial metric interior node_count via 0 0 )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "source_node" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compute_tree_distances_safety_wit_3 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "target_node" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compute_tree_distances_safety_wit_4 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ”
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ”
).

Definition compute_tree_distances_safety_wit_4_split_goal_1 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition compute_tree_distances_safety_wit_4_split_goal_2 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((INT_MIN) <= (((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ”
.

Definition compute_tree_distances_safety_wit_5 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((target_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (target_node + 1 )) ”
.

Definition compute_tree_distances_safety_wit_6 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compute_tree_distances_safety_wit_7 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) >= ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ ((target_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (target_node + 1 )) ”
.

Definition compute_tree_distances_safety_wit_8 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) >= ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compute_tree_distances_safety_wit_9 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ ((source_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source_node + 1 )) ”
.

Definition compute_tree_distances_safety_wit_10 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compute_tree_distances_safety_wit_11 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ ((via + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (via + 1 )) ”
.

Definition compute_tree_distances_safety_wit_12 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "via" ) )) # Int  |-> via)
  **  (IntArray2.full distances 300 300 partial )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compute_tree_distances_entail_wit_1 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop))))  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (TreeEdgeTable node_count edges metric interior )) (PreH4 : (TreeMetric node_count metric )) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 edges )
|--
  EX (partial: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count 0 0 0 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop))))  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (TreeEdgeTable node_count edges metric interior )) (PreH4 : (TreeMetric node_count metric )) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress edges metric_2 interior_2 node_count 0 0 0 ) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_2 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z)  `(Inhabited (@list Z)) (PreH1 : (via < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via <= node_count)) (PreH6 : (TreeEdgeTable node_count edges metric interior )) (PreH7 : (TreeMetric node_count metric )) (PreH8 : (TreeDistanceProgress partial metric interior node_count via 0 0 )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count via 0 0 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z)  `(Inhabited (@list Z)) (PreH1 : (via < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via <= node_count)) (PreH6 : (TreeEdgeTable node_count edges metric interior )) (PreH7 : (TreeMetric node_count metric )) (PreH8 : (TreeDistanceProgress partial metric interior node_count via 0 0 )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count via 0 0 ) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_3 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count via source_node 0 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count via source_node 0 ) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_4_1 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count via source_node (target_node + 1 ) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) metric_2 interior_2 node_count via source_node (target_node + 1 ) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) inhabitant) 0)) /\ ((Znth c (Znth r ((@replace_Znth (@list Z)) (source_node) (((@replace_Znth Z) (target_node) ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) )) ((Znth source_node partial inhabitant)))) (partial)) inhabitant) 0) <= 1000000))) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_4_2 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) >= ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count via source_node (target_node + 1 ) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) >= ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count via source_node (target_node + 1 ) ) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_5 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= (source_node + 1 )) ”
  &&  “ ((source_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count via (source_node + 1 ) 0 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= (source_node + 1 )) ”
  &&  “ ((source_node + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count via (source_node + 1 ) 0 ) ”
  &&  emp
).

Definition compute_tree_distances_entail_wit_6 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (partial_2: (@list (@list Z)))  (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= (via + 1 )) ”
  &&  “ ((via + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial_2 metric_2 interior_2 node_count (via + 1 ) 0 0 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial_2 inhabitant) 0)) /\ ((Znth c (Znth r partial_2 inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 partial_2 )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node <= node_count)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : (TreeDistanceProgress partial metric interior node_count via source_node 0 )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (0 <= (via + 1 )) ”
  &&  “ ((via + 1 ) <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeDistanceProgress partial metric_2 interior_2 node_count (via + 1 ) 0 0 ) ”
  &&  emp
).

Definition compute_tree_distances_return_wit_1 :=
(
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z)  `(Inhabited (@list Z)) (PreH1 : (via >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via <= node_count)) (PreH6 : (TreeEdgeTable node_count edges metric interior )) (PreH7 : (TreeMetric node_count metric )) (PreH8 : (TreeDistanceProgress partial metric interior node_count via 0 0 )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  EX (finished: (@list (@list Z)))  (routes: (Z -> (Z -> (Z -> Prop)))) ,
  “ (TreeEdgeTable node_count edges (TreeCell (finished)) routes ) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (edges: (@list (@list Z))) (node_count: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z)  `(Inhabited (@list Z)) (PreH1 : (via >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via <= node_count)) (PreH6 : (TreeEdgeTable node_count edges metric interior )) (PreH7 : (TreeMetric node_count metric )) (PreH8 : (TreeDistanceProgress partial metric interior node_count via 0 0 )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  EX (routes: (Z -> (Z -> (Z -> Prop)))) ,
  “ (TreeEdgeTable node_count edges (TreeCell (partial)) routes ) ”
  &&  “ (TreeMetric node_count (TreeCell (partial)) ) ”
  &&  emp
).

Definition compute_tree_distances_partial_solve_wit_1 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ (TreeDistanceProgress partial metric interior node_count via source_node target_node ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000))) ”
  &&  ((((distances + (source_node * (300 * sizeof(INT)))) + (via * sizeof(INT)))) # Int  |-> ((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (source_node * (300 * sizeof(INT)))) via 0 300 (Znth source_node partial inhabitant) )
  **  (IntArray2.missing_i distances source_node 0 300 300 partial )
.

Definition compute_tree_distances_partial_solve_wit_2 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ (TreeDistanceProgress partial metric interior node_count via source_node target_node ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000))) ”
  &&  ((((distances + (via * (300 * sizeof(INT)))) + (target_node * sizeof(INT)))) # Int  |-> ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (via * (300 * sizeof(INT)))) target_node 0 300 (Znth via partial inhabitant) )
  **  (IntArray2.missing_i distances via 0 300 300 partial )
.

Definition compute_tree_distances_partial_solve_wit_3 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= via)) (PreH5 : (via < node_count)) (PreH6 : (0 <= source_node)) (PreH7 : (source_node < node_count)) (PreH8 : (0 <= target_node)) (PreH9 : (target_node <= node_count)) (PreH10 : (TreeEdgeTable node_count edges metric interior )) (PreH11 : (TreeMetric node_count metric )) (PreH12 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ (TreeDistanceProgress partial metric interior node_count via source_node target_node ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000))) ”
  &&  ((((distances + (source_node * (300 * sizeof(INT)))) + (target_node * sizeof(INT)))) # Int  |-> ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (source_node * (300 * sizeof(INT)))) target_node 0 300 (Znth source_node partial inhabitant) )
  **  (IntArray2.missing_i distances source_node 0 300 300 partial )
.

Definition compute_tree_distances_partial_solve_wit_4 :=
forall (edges: (@list (@list Z))) (node_count: Z) (distances: Z) (partial: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (via: Z) (source_node: Z) (target_node: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0)))) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= via)) (PreH6 : (via < node_count)) (PreH7 : (0 <= source_node)) (PreH8 : (source_node < node_count)) (PreH9 : (0 <= target_node)) (PreH10 : (target_node <= node_count)) (PreH11 : (TreeEdgeTable node_count edges metric interior )) (PreH12 : (TreeMetric node_count metric )) (PreH13 : (TreeDistanceProgress partial metric interior node_count via source_node target_node )) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 partial )
|--
  “ ((((@Znth Z) (via) ((Znth source_node partial inhabitant)) (0)) + ((@Znth Z) (target_node) ((Znth via partial inhabitant)) (0)) ) < ((@Znth Z) (target_node) ((Znth source_node partial inhabitant)) (0))) ”
  &&  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= via) ”
  &&  “ (via < node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ (TreeDistanceProgress partial metric interior node_count via source_node target_node ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r partial inhabitant) 0)) /\ ((Znth c (Znth r partial inhabitant) 0) <= 1000000))) ”
  &&  ((((distances + (source_node * (300 * sizeof(INT)))) + (target_node * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (distances + (source_node * (300 * sizeof(INT)))) target_node 0 300 (Znth source_node partial inhabitant) )
  **  (IntArray2.missing_i distances source_node 0 300 300 partial )
.

(*----- Function find_tree_core -----*)

Definition find_tree_core_safety_wit_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  ((( &( "diameter_start" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  ((( &( "diameter_end" ) )) # Int  |->_)
  **  ((( &( "diameter_start" ) )) # Int  |-> 0)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_3 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  ((( &( "diameter_length" ) )) # Int  |->_)
  **  ((( &( "diameter_end" ) )) # Int  |-> 0)
  **  ((( &( "diameter_start" ) )) # Int  |-> 0)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_4 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  ((( &( "source_node" ) )) # Int  |->_)
  **  ((( &( "diameter_length" ) )) # Int  |-> 0)
  **  ((( &( "diameter_end" ) )) # Int  |-> 0)
  **  ((( &( "diameter_start" ) )) # Int  |-> 0)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_5 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  ((( &( "target_node" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_6 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> source_node)
  **  ((( &( "diameter_end" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_length" ) )) # Int  |-> ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)))
|--
  “ ((target_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (target_node + 1 )) ”
.

Definition find_tree_core_safety_wit_7 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> source_node)
  **  ((( &( "diameter_end" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_length" ) )) # Int  |-> ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_8 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
|--
  “ ((target_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (target_node + 1 )) ”
.

Definition find_tree_core_safety_wit_9 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "target_node" ) )) # Int  |-> target_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_10 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ ((source_node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (source_node + 1 )) ”
.

Definition find_tree_core_safety_wit_11 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "source_node" ) )) # Int  |-> source_node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_12 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "best" ) )) # Int  |-> diameter_length)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_13 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (start < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH17 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH18 : (0 <= best)) (PreH19 : (best <= diameter_length)) (PreH20 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best )),
  ((( &( "end" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_14 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) )) ”
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) )) ”
).

Definition find_tree_core_safety_wit_14_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition find_tree_core_safety_wit_14_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) )) ”
.

Definition find_tree_core_safety_wit_15 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) )) ”
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) )) ”
).

Definition find_tree_core_safety_wit_15_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition find_tree_core_safety_wit_15_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) )) ”
.

Definition find_tree_core_safety_wit_16 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  ((( &( "eccentricity" ) )) # Int  |->_)
  **  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_17 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  ((( &( "node" ) )) # Int  |->_)
  **  ((( &( "eccentricity" ) )) # Int  |-> 0)
  **  (IntArray2.full distances 300 300 finished )
  **  ((( &( "length" ) )) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition find_tree_core_safety_wit_18 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition find_tree_core_safety_wit_19 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length )) ”
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length )) ”
).

Definition find_tree_core_safety_wit_19_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) <= INT_MAX) ”
.

Definition find_tree_core_safety_wit_19_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((INT_MIN) <= ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length )) ”
.

Definition find_tree_core_safety_wit_20 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) )) ”
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) )) ”
).

Definition find_tree_core_safety_wit_20_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition find_tree_core_safety_wit_20_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((INT_MIN) <= (((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) )) ”
.

Definition find_tree_core_safety_wit_21 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "distance" ) )) # Int  |->_)
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition find_tree_core_safety_wit_22 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ))
|--
  “ ((node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (node + 1 )) ”
.

Definition find_tree_core_safety_wit_23 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_24 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ ((node + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (node + 1 )) ”
.

Definition find_tree_core_safety_wit_25 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "node" ) )) # Int  |-> node)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  ((( &( "length" ) )) # Int  |-> length)
  **  ((( &( "eccentricity" ) )) # Int  |-> eccentricity)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_26 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity < best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> eccentricity)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition find_tree_core_safety_wit_27 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity < best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> eccentricity)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_28 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity >= best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition find_tree_core_safety_wit_29 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity >= best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_30 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) > length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition find_tree_core_safety_wit_31 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) > length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_32 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <> diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ ((end_ + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (end_ + 1 )) ”
.

Definition find_tree_core_safety_wit_33 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <> diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
  **  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "end" ) )) # Int  |-> end_)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_safety_wit_34 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition find_tree_core_safety_wit_35 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "diameter_start" ) )) # Int  |-> diameter_start)
  **  ((( &( "diameter_end" ) )) # Int  |-> diameter_end)
  **  ((( &( "diameter_length" ) )) # Int  |-> diameter_length)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full distances 300 300 finished )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition find_tree_core_entail_wit_1 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count 0 0 0 0 0 ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  “ (TreeDiameterProgress (TreeCell (finished)) node_count 0 0 0 0 0 ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_1_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeMetric node_count (TreeCell (finished)) )) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))),
  (TreeDiameterProgress (TreeCell (finished)) node_count 0 0 0 0 0 )
.

Definition find_tree_core_entail_wit_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length ) ”
  &&  (IntArray2.full distances 300 300 finished )
.

Definition find_tree_core_entail_wit_3_1 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node < node_count) ”
  &&  “ (0 <= ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) source_node target_node ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  TT && emp 
|--
  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) source_node target_node ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) ) ”
  &&  “ (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= 1000000) ”
  &&  emp
).

Definition find_tree_core_entail_wit_3_1_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) source_node target_node ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) )
.

Definition find_tree_core_entail_wit_3_1_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= 1000000)
.

Definition find_tree_core_entail_wit_3_2 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= (target_node + 1 )) ”
  &&  “ ((target_node + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) diameter_start diameter_end diameter_length ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  TT && emp 
|--
  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) diameter_start diameter_end diameter_length ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_3_2_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) <= diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (TreeDiameterProgress (TreeCell (finished)) node_count source_node (target_node + 1 ) diameter_start diameter_end diameter_length )
.

Definition find_tree_core_entail_wit_4 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= (source_node + 1 )) ”
  &&  “ ((source_node + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count (source_node + 1 ) 0 diameter_start diameter_end diameter_length ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  TT && emp 
|--
  “ (TreeDiameterProgress (TreeCell (finished)) node_count (source_node + 1 ) 0 diameter_start diameter_end diameter_length ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_4_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (TreeDiameterProgress (TreeCell (finished)) node_count (source_node + 1 ) 0 diameter_start diameter_end diameter_length )
.

Definition find_tree_core_entail_wit_5 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length 0 0 diameter_length ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length 0 0 diameter_length ) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  emp
).

Definition find_tree_core_entail_wit_5_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length 0 0 diameter_length )
.

Definition find_tree_core_entail_wit_5_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  (TreeDiameter (TreeCell (finished)) node_count diameter_length )
.

Definition find_tree_core_entail_wit_5_split_goal_3 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (source_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (source_node >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node 0 diameter_start diameter_end diameter_length )),
  (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))
.

Definition find_tree_core_entail_wit_6 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (start < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH17 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH18 : (0 <= best)) (PreH19 : (best <= diameter_length)) (PreH20 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best ) ”
  &&  (IntArray2.full distances 300 300 finished )
.

Definition find_tree_core_entail_wit_7 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < node_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  “ (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) = (TreeCell (finished) (start) (end_))) ”
  &&  “ (0 <= ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ 0 0 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1000000) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  TT && emp 
|--
  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ 0 0 ) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (0 <= ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) = (TreeCell (finished) (start) (end_))) ”
  &&  emp
).

Definition find_tree_core_entail_wit_7_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (TreeEccentricityProgress (TreeCell (finished)) start end_ 0 0 )
.

Definition find_tree_core_entail_wit_7_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )
.

Definition find_tree_core_entail_wit_7_split_goal_3 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (0 <= ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
.

Definition find_tree_core_entail_wit_7_split_goal_4 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) = diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) = (TreeCell (finished) (start) (end_)))
.

Definition find_tree_core_entail_wit_8_1 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < node_count) ”
  &&  “ (0 <= (node + 1 )) ”
  &&  “ ((node + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  “ (length = (TreeCell (finished) (start) (end_))) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= length_limit) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) ) ”
  &&  “ (0 <= (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 )) ”
  &&  “ ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= 1000000) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  TT && emp 
|--
  “ ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= 1000000) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_8_1_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= 1000000)
.

Definition find_tree_core_entail_wit_8_1_split_goal_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) > eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) (((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) )
.

Definition find_tree_core_entail_wit_8_2 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < node_count) ”
  &&  “ (0 <= (node + 1 )) ”
  &&  “ ((node + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  “ (length = (TreeCell (finished) (start) (end_))) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= length_limit) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) eccentricity ) ”
  &&  “ (0 <= eccentricity) ”
  &&  “ (eccentricity <= 1000000) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  TT && emp 
|--
  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) eccentricity ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_8_2_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : ((((((@Znth Z) (start) ((Znth node finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)) ) - length ) ÷ 2 ) <= eccentricity)) (PreH2 : (node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (TreeEccentricityProgress (TreeCell (finished)) start end_ (node + 1 ) eccentricity )
.

Definition find_tree_core_entail_wit_9_1 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity < best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= eccentricity) ”
  &&  “ (eccentricity <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) eccentricity ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity < best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) eccentricity ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_9_1_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity < best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) eccentricity )
.

Definition find_tree_core_entail_wit_9_2 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity >= best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity >= best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_9_2_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (eccentricity >= best)) (PreH2 : (node >= node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ < node_count)) (PreH13 : (0 <= node)) (PreH14 : (node <= node_count)) (PreH15 : (0 <= diameter_start)) (PreH16 : (diameter_start < node_count)) (PreH17 : (0 <= diameter_end)) (PreH18 : (diameter_end < node_count)) (PreH19 : (0 <= diameter_length)) (PreH20 : (diameter_length <= 1000000)) (PreH21 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH22 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH23 : (0 <= best)) (PreH24 : (best <= diameter_length)) (PreH25 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH26 : (length = (TreeCell (finished) (start) (end_)))) (PreH27 : (0 <= length)) (PreH28 : (length <= length_limit)) (PreH29 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH30 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH31 : (0 <= eccentricity)) (PreH32 : (eccentricity <= 1000000)),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best )
.

Definition find_tree_core_entail_wit_9_3 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) > length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) > length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_9_3_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) > length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best )
.

Definition find_tree_core_entail_wit_9_4 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <> diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= (end_ + 1 )) ”
  &&  “ ((end_ + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <> diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_9_4_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)) + ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) ) + ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)) ) <> diameter_length)) (PreH2 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH3 : (end_ < node_count)) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeMetric node_count (TreeCell (finished)) )) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH10 : (0 <= start)) (PreH11 : (start < node_count)) (PreH12 : (0 <= end_)) (PreH13 : (end_ <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start (end_ + 1 ) best )
.

Definition find_tree_core_entail_wit_10 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length (start + 1 ) 0 best ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  TT && emp 
|--
  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length (start + 1 ) 0 best ) ”
  &&  emp
).

Definition find_tree_core_entail_wit_10_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length (start + 1 ) 0 best )
.

Definition find_tree_core_return_wit_1 :=
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (start >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH17 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH18 : (0 <= best)) (PreH19 : (best <= diameter_length)) (PreH20 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (TreeCoreResult (TreeCell (finished)) node_count length_limit best ) ”
  &&  (IntArray2.full distances 300 300 finished )
) \/
(
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (start >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH17 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH18 : (0 <= best)) (PreH19 : (best <= diameter_length)) (PreH20 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best )),
  TT && emp 
|--
  “ (TreeCoreResult (TreeCell (finished)) node_count length_limit best ) ”
  &&  emp
).

Definition find_tree_core_return_wit_1_split_goal_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (start: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (start >= node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start <= node_count)) (PreH10 : (0 <= diameter_start)) (PreH11 : (diameter_start < node_count)) (PreH12 : (0 <= diameter_end)) (PreH13 : (diameter_end < node_count)) (PreH14 : (0 <= diameter_length)) (PreH15 : (diameter_length <= 1000000)) (PreH16 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH17 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH18 : (0 <= best)) (PreH19 : (best <= diameter_length)) (PreH20 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start 0 best )),
  (TreeCoreResult (TreeCell (finished)) node_count length_limit best )
.

Definition find_tree_core_partial_solve_wit_1 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (target_node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= source_node)) (PreH9 : (source_node < node_count)) (PreH10 : (0 <= target_node)) (PreH11 : (target_node <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length ) ”
  &&  ((((distances + (source_node * (300 * sizeof(INT)))) + (target_node * sizeof(INT)))) # Int  |-> ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (source_node * (300 * sizeof(INT)))) target_node 0 300 (Znth source_node finished inhabitant) )
  **  (IntArray2.missing_i distances source_node 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_2 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (source_node: Z) (target_node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length)) (PreH2 : (target_node < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= source_node)) (PreH10 : (source_node < node_count)) (PreH11 : (0 <= target_node)) (PreH12 : (target_node <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)) > diameter_length) ”
  &&  “ (target_node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= source_node) ”
  &&  “ (source_node < node_count) ”
  &&  “ (0 <= target_node) ”
  &&  “ (target_node <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (TreeDiameterProgress (TreeCell (finished)) node_count source_node target_node diameter_start diameter_end diameter_length ) ”
  &&  ((((distances + (source_node * (300 * sizeof(INT)))) + (target_node * sizeof(INT)))) # Int  |-> ((@Znth Z) (target_node) ((Znth source_node finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (source_node * (300 * sizeof(INT)))) target_node 0 300 (Znth source_node finished inhabitant) )
  **  (IntArray2.missing_i distances source_node 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_3 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (end_ < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ <= node_count)) (PreH12 : (0 <= diameter_start)) (PreH13 : (diameter_start < node_count)) (PreH14 : (0 <= diameter_end)) (PreH15 : (diameter_end < node_count)) (PreH16 : (0 <= diameter_length)) (PreH17 : (diameter_length <= 1000000)) (PreH18 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH19 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH20 : (0 <= best)) (PreH21 : (best <= diameter_length)) (PreH22 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (end_ < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  ((((distances + (start * (300 * sizeof(INT)))) + (end_ * sizeof(INT)))) # Int  |-> ((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (start * (300 * sizeof(INT)))) end_ 0 300 (Znth start finished inhabitant) )
  **  (IntArray2.missing_i distances start 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_4 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit) ”
  &&  “ (end_ < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  ((((distances + (diameter_start * (300 * sizeof(INT)))) + (start * sizeof(INT)))) # Int  |-> ((@Znth Z) (start) ((Znth diameter_start finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (diameter_start * (300 * sizeof(INT)))) start 0 300 (Znth diameter_start finished inhabitant) )
  **  (IntArray2.missing_i distances diameter_start 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_5 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit)) (PreH2 : (end_ < node_count)) (PreH3 : (2 <= node_count)) (PreH4 : (node_count <= 300)) (PreH5 : (0 <= length_limit)) (PreH6 : (length_limit <= 1000)) (PreH7 : (TreeMetric node_count (TreeCell (finished)) )) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH9 : (0 <= start)) (PreH10 : (start < node_count)) (PreH11 : (0 <= end_)) (PreH12 : (end_ <= node_count)) (PreH13 : (0 <= diameter_start)) (PreH14 : (diameter_start < node_count)) (PreH15 : (0 <= diameter_end)) (PreH16 : (diameter_end < node_count)) (PreH17 : (0 <= diameter_length)) (PreH18 : (diameter_length <= 1000000)) (PreH19 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH20 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH21 : (0 <= best)) (PreH22 : (best <= diameter_length)) (PreH23 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )),
  (IntArray2.full distances 300 300 finished )
|--
  “ (((@Znth Z) (end_) ((Znth start finished inhabitant)) (0)) <= length_limit) ”
  &&  “ (end_ < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  ((((distances + (end_ * (300 * sizeof(INT)))) + (diameter_end * sizeof(INT)))) # Int  |-> ((@Znth Z) (diameter_end) ((Znth end_ finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (end_ * (300 * sizeof(INT)))) diameter_end 0 300 (Znth end_ finished inhabitant) )
  **  (IntArray2.missing_i distances end_ 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_6 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < node_count) ”
  &&  “ (0 <= node) ”
  &&  “ (node <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  “ (length = (TreeCell (finished) (start) (end_))) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= length_limit) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity ) ”
  &&  “ (0 <= eccentricity) ”
  &&  “ (eccentricity <= 1000000) ”
  &&  ((((distances + (node * (300 * sizeof(INT)))) + (start * sizeof(INT)))) # Int  |-> ((@Znth Z) (start) ((Znth node finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (node * (300 * sizeof(INT)))) start 0 300 (Znth node finished inhabitant) )
  **  (IntArray2.missing_i distances node 0 300 300 finished )
.

Definition find_tree_core_partial_solve_wit_7 :=
forall (finished: (@list (@list Z))) (node_count: Z) (length_limit: Z) (distances: Z) (start: Z) (end_: Z) (node: Z) (diameter_start: Z) (diameter_end: Z) (diameter_length: Z) (best: Z) (length: Z) (eccentricity: Z)  `(Inhabited (@list Z)) (PreH1 : (node < node_count)) (PreH2 : (2 <= node_count)) (PreH3 : (node_count <= 300)) (PreH4 : (0 <= length_limit)) (PreH5 : (length_limit <= 1000)) (PreH6 : (TreeMetric node_count (TreeCell (finished)) )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH8 : (0 <= start)) (PreH9 : (start < node_count)) (PreH10 : (0 <= end_)) (PreH11 : (end_ < node_count)) (PreH12 : (0 <= node)) (PreH13 : (node <= node_count)) (PreH14 : (0 <= diameter_start)) (PreH15 : (diameter_start < node_count)) (PreH16 : (0 <= diameter_end)) (PreH17 : (diameter_end < node_count)) (PreH18 : (0 <= diameter_length)) (PreH19 : (diameter_length <= 1000000)) (PreH20 : (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end)))) (PreH21 : (TreeDiameter (TreeCell (finished)) node_count diameter_length )) (PreH22 : (0 <= best)) (PreH23 : (best <= diameter_length)) (PreH24 : (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best )) (PreH25 : (length = (TreeCell (finished) (start) (end_)))) (PreH26 : (0 <= length)) (PreH27 : (length <= length_limit)) (PreH28 : (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ )) (PreH29 : (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity )) (PreH30 : (0 <= eccentricity)) (PreH31 : (eccentricity <= 1000000)),
  (IntArray2.full distances 300 300 finished )
|--
  “ (node < node_count) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (0 <= start) ”
  &&  “ (start < node_count) ”
  &&  “ (0 <= end_) ”
  &&  “ (end_ < node_count) ”
  &&  “ (0 <= node) ”
  &&  “ (node <= node_count) ”
  &&  “ (0 <= diameter_start) ”
  &&  “ (diameter_start < node_count) ”
  &&  “ (0 <= diameter_end) ”
  &&  “ (diameter_end < node_count) ”
  &&  “ (0 <= diameter_length) ”
  &&  “ (diameter_length <= 1000000) ”
  &&  “ (diameter_length = (TreeCell (finished) (diameter_start) (diameter_end))) ”
  &&  “ (TreeDiameter (TreeCell (finished)) node_count diameter_length ) ”
  &&  “ (0 <= best) ”
  &&  “ (best <= diameter_length) ”
  &&  “ (TreeCoreProgress (TreeCell (finished)) node_count length_limit diameter_start diameter_end diameter_length start end_ best ) ”
  &&  “ (length = (TreeCell (finished) (start) (end_))) ”
  &&  “ (0 <= length) ”
  &&  “ (length <= length_limit) ”
  &&  “ (TreeSubpath (TreeCell (finished)) length_limit diameter_start diameter_end diameter_length start end_ ) ”
  &&  “ (TreeEccentricityProgress (TreeCell (finished)) start end_ node eccentricity ) ”
  &&  “ (0 <= eccentricity) ”
  &&  “ (eccentricity <= 1000000) ”
  &&  ((((distances + (node * (300 * sizeof(INT)))) + (end_ * sizeof(INT)))) # Int  |-> ((@Znth Z) (end_) ((Znth node finished inhabitant)) (0)))
  **  (IntArray.missing_i (distances + (node * (300 * sizeof(INT)))) end_ 0 300 (Znth node finished inhabitant) )
  **  (IntArray2.missing_i distances node 0 300 300 finished )
.

(*----- Function minimum_tree_core_eccentricity -----*)

Definition minimum_tree_core_eccentricity_return_wit_1 :=
(
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (distances: Z) (finished: (@list (@list Z))) (routes: (Z -> (Z -> (Z -> Prop)))) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (TreeCoreResult (TreeCell (finished)) node_count length_limit retval )) (PreH2 : (TreeEdgeTable node_count edges (TreeCell (finished)) routes )) (PreH3 : (TreeMetric node_count (TreeCell (finished)) )) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH5 : (2 <= node_count)) (PreH6 : (node_count <= 300)) (PreH7 : (0 <= length_limit)) (PreH8 : (length_limit <= 1000)) (PreH9 : (TreeEdgeTable node_count edges metric interior )) (PreH10 : (TreeMetric node_count metric )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 finished )
|--
  EX (finished_2: (@list (@list Z))) ,
  “ (MinimumTreeCoreEccentricity edges node_count length_limit retval ) ”
  &&  (IntArray2.full distances 300 300 finished_2 )
) \/
(
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (finished: (@list (@list Z))) (routes: (Z -> (Z -> (Z -> Prop)))) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (TreeCoreResult (TreeCell (finished)) node_count length_limit retval )) (PreH2 : (TreeEdgeTable node_count edges (TreeCell (finished)) routes )) (PreH3 : (TreeMetric node_count (TreeCell (finished)) )) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH5 : (2 <= node_count)) (PreH6 : (node_count <= 300)) (PreH7 : (0 <= length_limit)) (PreH8 : (length_limit <= 1000)) (PreH9 : (TreeEdgeTable node_count edges metric interior )) (PreH10 : (TreeMetric node_count metric )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  TT && emp 
|--
  “ (MinimumTreeCoreEccentricity edges node_count length_limit retval ) ”
  &&  emp
).

Definition minimum_tree_core_eccentricity_return_wit_1_split_goal_1 :=
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (finished: (@list (@list Z))) (routes: (Z -> (Z -> (Z -> Prop)))) (retval: Z)  `(Inhabited (@list Z)) (PreH1 : (TreeCoreResult (TreeCell (finished)) node_count length_limit retval )) (PreH2 : (TreeEdgeTable node_count edges (TreeCell (finished)) routes )) (PreH3 : (TreeMetric node_count (TreeCell (finished)) )) (PreH4 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH5 : (2 <= node_count)) (PreH6 : (node_count <= 300)) (PreH7 : (0 <= length_limit)) (PreH8 : (length_limit <= 1000)) (PreH9 : (TreeEdgeTable node_count edges metric interior )) (PreH10 : (TreeMetric node_count metric )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  (MinimumTreeCoreEccentricity edges node_count length_limit retval )
.

Definition minimum_tree_core_eccentricity_partial_solve_wit_1_pure :=
(
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeEdgeTable node_count edges metric interior )) (PreH6 : (TreeMetric node_count metric )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 edges )
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
) \/
(
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (length_limit <= INT_MAX)) (PreH2 : (node_count <= INT_MAX)) (PreH3 : (length_limit >= INT_MIN)) (PreH4 : (node_count >= INT_MIN)) (PreH5 : (2 <= node_count)) (PreH6 : (node_count <= 300)) (PreH7 : (0 <= length_limit)) (PreH8 : (length_limit <= 1000)) (PreH9 : (TreeEdgeTable node_count edges metric interior )) (PreH10 : (TreeMetric node_count metric )) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  ((( &( "node_count" ) )) # Int  |-> node_count)
  **  ((( &( "length_limit" ) )) # Int  |-> length_limit)
  **  ((( &( "distances" ) )) # Ptr  |-> distances)
  **  (IntArray2.full distances 300 300 edges )
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (TreeMetric node_count metric_2 ) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
).

Definition minimum_tree_core_eccentricity_partial_solve_wit_1_aux :=
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (distances: Z)  `(Inhabited (@list Z)) (PreH1 : (2 <= node_count)) (PreH2 : (node_count <= 300)) (PreH3 : (0 <= length_limit)) (PreH4 : (length_limit <= 1000)) (PreH5 : (TreeEdgeTable node_count edges metric interior )) (PreH6 : (TreeMetric node_count metric )) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 edges )
|--
  EX (metric_2: (Z -> (Z -> Z)))  (interior_2: (Z -> (Z -> (Z -> Prop)))) ,
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (TreeEdgeTable node_count edges metric_2 interior_2 ) ”
  &&  “ (TreeMetric node_count metric_2 ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000))) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 edges )
.

Definition minimum_tree_core_eccentricity_partial_solve_wit_1 := minimum_tree_core_eccentricity_partial_solve_wit_1_pure -> minimum_tree_core_eccentricity_partial_solve_wit_1_aux.

Definition minimum_tree_core_eccentricity_partial_solve_wit_2 :=
forall (edges: (@list (@list Z))) (metric: (Z -> (Z -> Z))) (interior: (Z -> (Z -> (Z -> Prop)))) (node_count: Z) (length_limit: Z) (distances: Z) (finished: (@list (@list Z))) (routes: (Z -> (Z -> (Z -> Prop))))  `(Inhabited (@list Z)) (PreH1 : (TreeEdgeTable node_count edges (TreeCell (finished)) routes )) (PreH2 : (TreeMetric node_count (TreeCell (finished)) )) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000)))) (PreH4 : (2 <= node_count)) (PreH5 : (node_count <= 300)) (PreH6 : (0 <= length_limit)) (PreH7 : (length_limit <= 1000)) (PreH8 : (TreeEdgeTable node_count edges metric interior )) (PreH9 : (TreeMetric node_count metric )) (PreH10 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000)))),
  (IntArray2.full distances 300 300 finished )
|--
  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (TreeEdgeTable node_count edges (TreeCell (finished)) routes ) ”
  &&  “ (TreeMetric node_count (TreeCell (finished)) ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r finished inhabitant) 0)) /\ ((Znth c (Znth r finished inhabitant) 0) <= 1000000))) ”
  &&  “ (2 <= node_count) ”
  &&  “ (node_count <= 300) ”
  &&  “ (0 <= length_limit) ”
  &&  “ (length_limit <= 1000) ”
  &&  “ (TreeEdgeTable node_count edges metric interior ) ”
  &&  “ (TreeMetric node_count metric ) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < node_count)) /\ (0 <= c)) /\ (c < node_count)) -> ((0 <= (Znth c (Znth r edges inhabitant) 0)) /\ ((Znth c (Znth r edges inhabitant) 0) <= 1000000))) ”
  &&  (IntArray2.full distances 300 300 finished )
.

Module Type VC_Correct.

Include array2_Strategy_Correct.

Axiom proof_of_compute_tree_distances_safety_wit_1 : compute_tree_distances_safety_wit_1.
Axiom proof_of_compute_tree_distances_safety_wit_2 : compute_tree_distances_safety_wit_2.
Axiom proof_of_compute_tree_distances_safety_wit_3 : compute_tree_distances_safety_wit_3.
Axiom proof_of_compute_tree_distances_safety_wit_4 : compute_tree_distances_safety_wit_4.
Axiom proof_of_compute_tree_distances_safety_wit_5 : compute_tree_distances_safety_wit_5.
Axiom proof_of_compute_tree_distances_safety_wit_6 : compute_tree_distances_safety_wit_6.
Axiom proof_of_compute_tree_distances_safety_wit_7 : compute_tree_distances_safety_wit_7.
Axiom proof_of_compute_tree_distances_safety_wit_8 : compute_tree_distances_safety_wit_8.
Axiom proof_of_compute_tree_distances_safety_wit_9 : compute_tree_distances_safety_wit_9.
Axiom proof_of_compute_tree_distances_safety_wit_10 : compute_tree_distances_safety_wit_10.
Axiom proof_of_compute_tree_distances_safety_wit_11 : compute_tree_distances_safety_wit_11.
Axiom proof_of_compute_tree_distances_safety_wit_12 : compute_tree_distances_safety_wit_12.
Axiom proof_of_compute_tree_distances_entail_wit_1 : compute_tree_distances_entail_wit_1.
Axiom proof_of_compute_tree_distances_entail_wit_2 : compute_tree_distances_entail_wit_2.
Axiom proof_of_compute_tree_distances_entail_wit_3 : compute_tree_distances_entail_wit_3.
Axiom proof_of_compute_tree_distances_entail_wit_4_1 : compute_tree_distances_entail_wit_4_1.
Axiom proof_of_compute_tree_distances_entail_wit_4_2 : compute_tree_distances_entail_wit_4_2.
Axiom proof_of_compute_tree_distances_entail_wit_5 : compute_tree_distances_entail_wit_5.
Axiom proof_of_compute_tree_distances_entail_wit_6 : compute_tree_distances_entail_wit_6.
Axiom proof_of_compute_tree_distances_return_wit_1 : compute_tree_distances_return_wit_1.
Axiom proof_of_compute_tree_distances_partial_solve_wit_1 : compute_tree_distances_partial_solve_wit_1.
Axiom proof_of_compute_tree_distances_partial_solve_wit_2 : compute_tree_distances_partial_solve_wit_2.
Axiom proof_of_compute_tree_distances_partial_solve_wit_3 : compute_tree_distances_partial_solve_wit_3.
Axiom proof_of_compute_tree_distances_partial_solve_wit_4 : compute_tree_distances_partial_solve_wit_4.
Axiom proof_of_find_tree_core_safety_wit_1 : find_tree_core_safety_wit_1.
Axiom proof_of_find_tree_core_safety_wit_2 : find_tree_core_safety_wit_2.
Axiom proof_of_find_tree_core_safety_wit_3 : find_tree_core_safety_wit_3.
Axiom proof_of_find_tree_core_safety_wit_4 : find_tree_core_safety_wit_4.
Axiom proof_of_find_tree_core_safety_wit_5 : find_tree_core_safety_wit_5.
Axiom proof_of_find_tree_core_safety_wit_6 : find_tree_core_safety_wit_6.
Axiom proof_of_find_tree_core_safety_wit_7 : find_tree_core_safety_wit_7.
Axiom proof_of_find_tree_core_safety_wit_8 : find_tree_core_safety_wit_8.
Axiom proof_of_find_tree_core_safety_wit_9 : find_tree_core_safety_wit_9.
Axiom proof_of_find_tree_core_safety_wit_10 : find_tree_core_safety_wit_10.
Axiom proof_of_find_tree_core_safety_wit_11 : find_tree_core_safety_wit_11.
Axiom proof_of_find_tree_core_safety_wit_12 : find_tree_core_safety_wit_12.
Axiom proof_of_find_tree_core_safety_wit_13 : find_tree_core_safety_wit_13.
Axiom proof_of_find_tree_core_safety_wit_14 : find_tree_core_safety_wit_14.
Axiom proof_of_find_tree_core_safety_wit_15 : find_tree_core_safety_wit_15.
Axiom proof_of_find_tree_core_safety_wit_16 : find_tree_core_safety_wit_16.
Axiom proof_of_find_tree_core_safety_wit_17 : find_tree_core_safety_wit_17.
Axiom proof_of_find_tree_core_safety_wit_18 : find_tree_core_safety_wit_18.
Axiom proof_of_find_tree_core_safety_wit_19 : find_tree_core_safety_wit_19.
Axiom proof_of_find_tree_core_safety_wit_20 : find_tree_core_safety_wit_20.
Axiom proof_of_find_tree_core_safety_wit_21 : find_tree_core_safety_wit_21.
Axiom proof_of_find_tree_core_safety_wit_22 : find_tree_core_safety_wit_22.
Axiom proof_of_find_tree_core_safety_wit_23 : find_tree_core_safety_wit_23.
Axiom proof_of_find_tree_core_safety_wit_24 : find_tree_core_safety_wit_24.
Axiom proof_of_find_tree_core_safety_wit_25 : find_tree_core_safety_wit_25.
Axiom proof_of_find_tree_core_safety_wit_26 : find_tree_core_safety_wit_26.
Axiom proof_of_find_tree_core_safety_wit_27 : find_tree_core_safety_wit_27.
Axiom proof_of_find_tree_core_safety_wit_28 : find_tree_core_safety_wit_28.
Axiom proof_of_find_tree_core_safety_wit_29 : find_tree_core_safety_wit_29.
Axiom proof_of_find_tree_core_safety_wit_30 : find_tree_core_safety_wit_30.
Axiom proof_of_find_tree_core_safety_wit_31 : find_tree_core_safety_wit_31.
Axiom proof_of_find_tree_core_safety_wit_32 : find_tree_core_safety_wit_32.
Axiom proof_of_find_tree_core_safety_wit_33 : find_tree_core_safety_wit_33.
Axiom proof_of_find_tree_core_safety_wit_34 : find_tree_core_safety_wit_34.
Axiom proof_of_find_tree_core_safety_wit_35 : find_tree_core_safety_wit_35.
Axiom proof_of_find_tree_core_entail_wit_1 : find_tree_core_entail_wit_1.
Axiom proof_of_find_tree_core_entail_wit_2 : find_tree_core_entail_wit_2.
Axiom proof_of_find_tree_core_entail_wit_3_1 : find_tree_core_entail_wit_3_1.
Axiom proof_of_find_tree_core_entail_wit_3_2 : find_tree_core_entail_wit_3_2.
Axiom proof_of_find_tree_core_entail_wit_4 : find_tree_core_entail_wit_4.
Axiom proof_of_find_tree_core_entail_wit_5 : find_tree_core_entail_wit_5.
Axiom proof_of_find_tree_core_entail_wit_6 : find_tree_core_entail_wit_6.
Axiom proof_of_find_tree_core_entail_wit_7 : find_tree_core_entail_wit_7.
Axiom proof_of_find_tree_core_entail_wit_8_1 : find_tree_core_entail_wit_8_1.
Axiom proof_of_find_tree_core_entail_wit_8_2 : find_tree_core_entail_wit_8_2.
Axiom proof_of_find_tree_core_entail_wit_9_1 : find_tree_core_entail_wit_9_1.
Axiom proof_of_find_tree_core_entail_wit_9_2 : find_tree_core_entail_wit_9_2.
Axiom proof_of_find_tree_core_entail_wit_9_3 : find_tree_core_entail_wit_9_3.
Axiom proof_of_find_tree_core_entail_wit_9_4 : find_tree_core_entail_wit_9_4.
Axiom proof_of_find_tree_core_entail_wit_10 : find_tree_core_entail_wit_10.
Axiom proof_of_find_tree_core_return_wit_1 : find_tree_core_return_wit_1.
Axiom proof_of_find_tree_core_partial_solve_wit_1 : find_tree_core_partial_solve_wit_1.
Axiom proof_of_find_tree_core_partial_solve_wit_2 : find_tree_core_partial_solve_wit_2.
Axiom proof_of_find_tree_core_partial_solve_wit_3 : find_tree_core_partial_solve_wit_3.
Axiom proof_of_find_tree_core_partial_solve_wit_4 : find_tree_core_partial_solve_wit_4.
Axiom proof_of_find_tree_core_partial_solve_wit_5 : find_tree_core_partial_solve_wit_5.
Axiom proof_of_find_tree_core_partial_solve_wit_6 : find_tree_core_partial_solve_wit_6.
Axiom proof_of_find_tree_core_partial_solve_wit_7 : find_tree_core_partial_solve_wit_7.
Axiom proof_of_minimum_tree_core_eccentricity_return_wit_1 : minimum_tree_core_eccentricity_return_wit_1.
Axiom proof_of_minimum_tree_core_eccentricity_partial_solve_wit_1_pure : minimum_tree_core_eccentricity_partial_solve_wit_1_pure.
Axiom proof_of_minimum_tree_core_eccentricity_partial_solve_wit_1 : minimum_tree_core_eccentricity_partial_solve_wit_1.
Axiom proof_of_minimum_tree_core_eccentricity_partial_solve_wit_2 : minimum_tree_core_eccentricity_partial_solve_wit_2.

End VC_Correct.
