import GraphLib

set_option warningAsError true

namespace GraphLibTests.AlgorithmsContracts
open GraphLib MaxMinLib GraphLib.examples.floyd GraphLib.examples.dijkstra
open GraphLib.undirected.tree GraphLib.examples.prim GraphLib.examples.kruskal
universe u v w p

section ShortestPaths
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  {P : Type p} [pa : Path G V E P] [em : EmptyPath G V E P pa] [si : SinglePath G V E P pa]
  [co : ConcatPath G V E P pa] [Destruct1nPath G V E P pa em si co] [EdgeWeight G E]
  (g : G) (nonneg : ∀ e : E, Z_op_le (some 0) (weight g e))
local notation "MIN" => min_value_weight_epath_in_vset (P := P)
local notation "EP" => valid_epath (P := P)
example (u v : V) (es : List E) : EP g u es v -> Z_op_le (some 0) (epath_weight g es) :=
  non_neg_epath g (weight_nonneg := nonneg) u es v
example (u : V) (es : List E) : EP g u es u -> Z_op_le (some 0) (epath_weight g es) :=
  non_neg_loop g (weight_nonneg := nonneg) u es
example (u v : V) (es : List E) : EP g u es v -> Z_op_le (some 0) (epath_weight g es) :=
  valid_epath_non_neg g (weight_nonneg := nonneg) u es v
example (u : V) : min_value_weight_epath (P := P) g u u (some 0) :=
  min_value_weight_epath_refl g (weight_nonneg := nonneg) u
example (u : V) (S : V -> Prop) : MIN g u u S (some 0) :=
  min_value_weight_epath_in_vset_refl g (weight_nonneg := nonneg) u S
example (u v : V) (S : V -> Prop) : ∃ d, MIN g u v S d :=
  min_value_weight_epath_in_vset_exist g (weight_nonneg := nonneg) u v S
example (u v : V) : ∃ d, min_value_weight_epath (P := P) g u v d :=
  min_value_weight_epath_exist g (weight_nonneg := nonneg) u v

variable [StepUniqueDirected G V E] (hg : gvalid g)
example (hg' : gvalid g) (hl' : ∀ (a : V) (es : List E), EP g a es a -> Z_op_le (some 0) (epath_weight g es))
    (S : V -> Prop) (k v : V) (d : Option Int) :
    MIN g k v S d ↔ MIN g k v (Sets.union S (Sets.singleton k)) d :=
  floyd_warshall_update_start (g := g) (P := P) (g_valid := hg') (non_neg_loop := hl') S k v d
example (hg' : gvalid g) (hl' : ∀ (a : V) (es : List E), EP g a es a -> Z_op_le (some 0) (epath_weight g es))
    (S : V -> Prop) (u k : V) (d : Option Int) :
    MIN g u k S d ↔ MIN g u k (Sets.union S (Sets.singleton k)) d :=
  floyd_warshall_update_end (g := g) (P := P) (g_valid := hg') (non_neg_loop := hl') S u k d
example (hg' : gvalid g) (hl' : ∀ (a : V) (es : List E), EP g a es a -> Z_op_le (some 0) (epath_weight g es))
    (S : V -> Prop) (u v k : V) (duv duk dkv : Option Int) :
    MIN g u v S duv -> MIN g u k S duk -> MIN g k v S dkv ->
    MIN g u v (Sets.union S (Sets.singleton k)) (Z_op_min duv (Z_op_plus duk dkv)) :=
  floyd_warshall_step_spec (g := g) (P := P) (g_valid := hg') (non_neg_loop := hl') S u v k duv duk dkv
example (src u : V) (S : V -> Prop) (dist : V -> Option Int) :
    (∀ v, ¬S v -> MIN g src v S (dist v)) -> min_object_of_subset Z_op_le (fun v => ¬S v) dist u ->
    min_value_weight_epath (P := P) g src u (dist u) :=
  dijkstra_greedy_choice_correct g (g_valid := hg) (weight_nonneg := nonneg) u S dist
example [SimpleGraph G V E] (src u v : V) (e : E) (S : V -> Prop) (dist : V -> Option Int) :
    (∀ v, S v -> min_value_weight_epath (P := P) g src v (dist v) ∧ MIN g src v S (dist v)) ->
    (∀ v, ¬S v -> MIN g src v S (dist v)) ->
    (∀ u v, S u -> ¬S v -> Z_op_le (dist u) (dist v)) -> ¬S u -> ¬S v -> step_aux g e u v ->
    MIN g src v (Sets.union S (Sets.singleton u)) (Z_op_min (dist v) (Z_op_plus (dist u) (weight g e))) :=
  dijkstra_relax_edge_correct g (g_valid := hg) (weight_nonneg := nonneg) u v e S dist
example (src u v : V) (S : V -> Prop) (dist : V -> Option Int) :
    (∀ v, S v -> min_value_weight_epath (P := P) g src v (dist v) ∧ MIN g src v S (dist v)) ->
    (∀ v, ¬S v -> MIN g src v S (dist v)) ->
    (∀ u v, S u -> ¬S v -> Z_op_le (dist u) (dist v)) -> ¬S u -> ¬S v -> (¬∃ e, step_aux g e u v) ->
    MIN g src v (Sets.union S (Sets.singleton u)) (dist v) :=
  dijkstra_relax_edge_correct' g (g_valid := hg) (weight_nonneg := nonneg) u v S dist
end ShortestPaths

-- This interface deliberately has no nonnegative-weight, validity, uniqueness, or empty-path assumptions.
section Visited
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  {P : Type p} [pa : Path G V E P] [SinglePath G V E P pa] [ConcatPath G V E P pa] [EdgeWeight G E]
example (g : G) (src u v : V) (S : V -> Prop) (e : E) (dist : V -> Option Int) :
    min_value_weight_epath (P := P) g src v (dist v) ->
    min_value_weight_epath_in_vset (P := P) g src u S (dist u) -> step_aux g e u v ->
    Z_op_le (dist v) (Z_op_plus (dist u) (weight g e)) := dijkstra_visited_keep g u v S e dist
end Visited

example (n : Nat) (P : Nat -> Prop) :
    (∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m -> ¬P k) ∨ (∀ m, m ≤ n -> ¬P m) := nat_min_bounded n P
example (n : Nat) (P : Nat -> Prop) : P n -> ∃ m, P m ∧ ∀ k, P k -> m ≤ k := nat_min_strong n P
example (n : Int) (P : Int -> Prop) : P n -> (∀ k, P k -> 0 ≤ k) -> ∃ m, P m ∧ ∀ k, P k -> m ≤ k :=
  Z_min_strong n P

section Exchange
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [NoEmptyEdge G V E] [StepUniqueUndirected G V E] [UndirectedGraph G V E]
  [GraphLib.addEdgeExist G V E] {P : Type p} [pa : Path G V E P] [em : EmptyPath G V E P pa]
  [si : SinglePath G V E P pa] [co : ConcatPath G V E P pa] [Destruct1nPath G V E P pa em si co]
  [Tree G V E P] [EdgeWeight G E]
local notation "TR" => tree (P := P)
local notation "MST" => is_mst (P := P)
local notation "SEP" => is_simple_epath (P := P)
example [EListBijective G V E] (r : G) (hr : gvalid r) (g1 g2 : G) (u v : V) (e : E) :
    (gvalid g1 ∧ TR g1 ∧ ∃ y1, MST r y1 ∧ subgraph2 g1 y1) -> step_aux r e u v ->
    vvalid g1 u -> ¬vvalid g1 v -> addEdge g1 g2 u v e ->
    min_object_of_subset Z_op_le (fun e => ∃ u v, vvalid g1 u ∧ ¬vvalid g1 v ∧ step_aux r e u v) (weight r) e ->
    ∃ y2, MST r y2 ∧ subgraph2 g2 y2 := prim_step r (r_valid := hr) g1 g2 u v e
example [FiniteGraph G V E] [SimpleGraph G V E] (r : G) (hr : gvalid r) (g1 g2 : G) (u v : V) (e : E) :
    (gvalid g1 ∧ (∀ u, ¬∃ p, SEP g1 u p u ∧ p ≠ []) ∧ ∃ y1, MST r y1 ∧ subgraph2 g1 y1) ->
    step_aux r e u v -> addEdge g1 g2 u v e ->
    min_object_of_subset Z_op_le (fun e => ∀ u v, step_aux r e u v -> ¬reachable g1 u v) (weight r) e ->
    (∀ u, ¬∃ p, SEP g2 u p u ∧ p ≠ []) ∧ ∃ y2, MST r y2 ∧ subgraph2 g2 y2 :=
  kruskal_step r (r_valid := hr) g1 g2 u v e
end Exchange
end GraphLibTests.AlgorithmsContracts
