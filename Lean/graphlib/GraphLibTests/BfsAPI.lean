import GraphLib.reachable.bfs_dist
import Lean

#check GraphLib.path_of_len
#check GraphLib.pol_0
#check GraphLib.pol_S
#check GraphLib.bfs_dist
#check GraphLib.bfs_dist_le
#check GraphLib.path_of_len_0_eq
#check GraphLib.bfs_dist_src_0
#check GraphLib.bfs_dist_0_iff_src
#check GraphLib.bfs_dist_le_0_iff_src
#check GraphLib.path_of_len_S_inv
#check GraphLib.path_of_len_min
#check GraphLib.path_of_len_reachable
#check GraphLib.reachable_path_of_len
#check GraphLib.reachable_iff_bfs_dist
#check GraphLib.bfs_dist_unique
#check GraphLib.bfs_dist_le_of_dist
#check GraphLib.bfs_dist_not_le_lt
#check GraphLib.bfs_dist_S_pred
#check GraphLib.bfs_dist_no_layer_succ
#check GraphLib.bfs_dist_no_layer_ge
#check GraphLib.bfs_dist_le_S_inv
#check GraphLib.bfs_dist_vvalid
#check GraphLib.finite_bfs_dist_bound_list
#check GraphLib.finite_bfs_dist_bound

namespace GraphLibTests.BfsAPI

open GraphLib Lean
universe u v w

section SourceContracts

variable {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g : G) (src : V)

example : V -> V -> Nat -> Prop := @path_of_len G V E graph g
example : ∀ u, path_of_len g u u 0 := @pol_0 G V E graph g
example : ∀ u w v d, path_of_len g u w d -> step g w v -> path_of_len g u v (Nat.succ d) :=
  @pol_S G V E graph g
example (v : V) (d : Nat) : bfs_dist g src v d ↔
    path_of_len g src v d ∧ ∀ d', path_of_len g src v d' -> d ≤ d' := Iff.rfl
example (v : V) (d : Nat) : bfs_dist_le g src v d ↔
    ∃ d', bfs_dist g src v d' ∧ d' ≤ d := Iff.rfl
example : ∀ u v, path_of_len g u v 0 -> v = u := @path_of_len_0_eq G V E graph g
example : bfs_dist g src src 0 := @bfs_dist_src_0 G V E graph g src
example : ∀ v, bfs_dist g src v 0 ↔ v = src := @bfs_dist_0_iff_src G V E graph g src
example : ∀ v, bfs_dist_le g src v 0 ↔ v = src := @bfs_dist_le_0_iff_src G V E graph g src
example : ∀ u v d, path_of_len g u v (Nat.succ d) -> ∃ w, path_of_len g u w d ∧ step g w v :=
  @path_of_len_S_inv G V E graph g
example : ∀ v n, path_of_len g src v n -> ∃ d, bfs_dist g src v d ∧ d ≤ n :=
  @path_of_len_min G V E graph g src
example : ∀ u v d, path_of_len g u v d -> reachable g u v := @path_of_len_reachable G V E graph g
example : ∀ v, reachable g src v -> ∃ d, path_of_len g src v d :=
  @reachable_path_of_len G V E graph g src
example : ∀ v, reachable g src v ↔ ∃ d, bfs_dist g src v d :=
  @reachable_iff_bfs_dist G V E graph g src
example : ∀ v d1 d2, bfs_dist g src v d1 -> bfs_dist g src v d2 -> d1 = d2 :=
  @bfs_dist_unique G V E graph g src
example : ∀ v d d', bfs_dist g src v d' -> d' ≤ d -> bfs_dist_le g src v d :=
  @bfs_dist_le_of_dist G V E graph g src
example : ∀ v d d', bfs_dist g src v d -> d' < d -> ¬ bfs_dist_le g src v d' :=
  @bfs_dist_not_le_lt G V E graph g src
example : ∀ v d, bfs_dist g src v (Nat.succ d) -> ∃ u, bfs_dist g src u d ∧ step g u v :=
  @bfs_dist_S_pred G V E graph g src
example : ∀ d, (∀ v, ¬ bfs_dist g src v d) -> ∀ v, ¬ bfs_dist g src v (Nat.succ d) :=
  @bfs_dist_no_layer_succ G V E graph g src
example : ∀ d k, d ≤ k -> (∀ v, ¬ bfs_dist g src v d) -> ∀ v, ¬ bfs_dist g src v k :=
  @bfs_dist_no_layer_ge G V E graph g src
example : ∀ v d, bfs_dist_le g src v (Nat.succ d) -> bfs_dist_le g src v d ∨ bfs_dist g src v (Nat.succ d) :=
  @bfs_dist_le_S_inv G V E graph g src
example : ∀ l : List V, ∃ dmax, ∀ v d, v ∈ l -> bfs_dist g src v d -> d ≤ dmax :=
  @finite_bfs_dist_bound_list G V E graph g src

example (Q : V -> V -> Nat -> Prop) (h0 : ∀ x, Q x x 0)
    (hs : ∀ x y z n, path_of_len g x y n -> step g y z -> Q x y n -> Q x z (Nat.succ n))
    (x y : V) (n : Nat) (hp : path_of_len g x y n) : Q x y n := by
  induction hp with
  | pol_0 => exact h0 x
  | pol_S y z n hp he ih => exact hs x y z n hp he ih

example (x y : V) (n : Nat) (hp : path_of_len g x y n) : True :=
  match hp with
  | pol_0 _ _ => True.intro
  | pol_S _ _ _ _ _ _ _ => True.intro

variable [gv : GValid G] [sv : StepValid G V E]

example : vvalid g src -> ∀ v d, bfs_dist g src v d -> vvalid g v :=
  @bfs_dist_vvalid G V E graph g src gv sv

variable [fg : FiniteGraph G V E]

example : gvalid g -> vvalid g src -> ∃ dmax, ∀ v d, bfs_dist g src v d -> d ≤ dmax :=
  @finite_bfs_dist_bound G V E graph g src gv sv fg

end SourceContracts

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body bi => bi :: binderKinds body
  | _ => []

run_cmd do
  let groups : List (List Name × Nat) := [
    ([``GraphLib.path_of_len, ``GraphLib.bfs_dist, ``GraphLib.bfs_dist_le], 4),
    ([``GraphLib.pol_0, ``GraphLib.bfs_dist_src_0], 2),
    ([``GraphLib.pol_S, ``GraphLib.bfs_dist_unique, ``GraphLib.bfs_dist_le_of_dist], 7),
    ([``GraphLib.path_of_len_0_eq, ``GraphLib.reachable_path_of_len], 4),
    ([``GraphLib.bfs_dist_0_iff_src, ``GraphLib.bfs_dist_le_0_iff_src,
      ``GraphLib.reachable_iff_bfs_dist, ``GraphLib.finite_bfs_dist_bound_list], 3),
    ([``GraphLib.path_of_len_S_inv, ``GraphLib.path_of_len_min,
      ``GraphLib.path_of_len_reachable, ``GraphLib.bfs_dist_S_pred, ``GraphLib.bfs_dist_le_S_inv], 5),
    ([``GraphLib.bfs_dist_not_le_lt, ``GraphLib.bfs_dist_no_layer_ge], 7),
    ([``GraphLib.bfs_dist_no_layer_succ], 5)]
  let basic := groups.flatMap fun (names, n) => names.map fun name =>
    (name, [.implicit, .implicit, .implicit, .instImplicit] ++ List.replicate n .default)
  let contracts := basic ++ [
    (``GraphLib.bfs_dist_vvalid,
      [.implicit, .implicit, .implicit, .instImplicit, .default, .default,
       .instImplicit, .instImplicit, .default, .default, .default, .default]),
    (``GraphLib.finite_bfs_dist_bound,
      [.implicit, .implicit, .implicit, .instImplicit, .default, .default,
       .instImplicit, .instImplicit, .instImplicit, .default, .default])]
  unless contracts.length == 24 && (contracts.map Prod.fst).eraseDups.length == 24 do
    throwError "BFS API contract inventory must contain exactly 24 distinct names"
  for (name, expected) in contracts do
    let ci <- getConstInfo name
    unless binderKinds ci.type == expected do
      throwError "BFS binder contract changed: {name}"
    for ax in <- collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  match <- getConstInfo ``GraphLib.path_of_len with
  | .inductInfo info =>
      unless info.ctors == [``GraphLib.path_of_len.pol_0, ``GraphLib.path_of_len.pol_S] do
        throwError "BFS constructor order changed"
  | _ => throwError "path_of_len must remain an inductive relation"

#print axioms GraphLib.path_of_len_min
#print axioms GraphLib.reachable_iff_bfs_dist
#print axioms GraphLib.bfs_dist_S_pred
#print axioms GraphLib.finite_bfs_dist_bound

end GraphLibTests.BfsAPI
