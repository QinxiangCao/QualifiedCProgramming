import AUXLib.BinaryTree.Automation

set_option warningAsError true
set_option linter.unusedVariables false

open AUXLib.BinaryTree AUXLib.BinaryTree.KEY_NOTAIION_SIG
open AUXLib.BinaryTree.Abstraction

namespace AUXLibBinaryTreeAutomationTests

universe u v w k a
variable {N : NODE_SIG.{u}} (T : BIN_TREE_SIG.{u, v, max u w} N)
  (K : KEY_SIG.{u, k} N) (V : VALUE_SIG.{u, a} N)

local notation "ks" => SearchTree.key_set T K
local notation "dom" => MAP_SIG.domain K V
local notation "merge" => MAP_SIG.merge K V
local notation "single" => fun n => MAP_SIG.singleton K V (K.of_node n) (V.of_node n)

theorem unfold_tree (n : N.t) (l r : T.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (H : keys_list_lt K [ks (T.make_tree n l r)]) :
    keys_list_lt K [ks l, Sets_singleton_setoid K (K.of_node n), ks r] := by
  unfold_make_tree_in_keys_list_lt H
  guard_hyp H : keys_list_lt K [ks l, Sets_singleton_setoid K (K.of_node n), ks r]
  fail_if_success have _ := hs
  have : SearchTree.SearchTree T K l := by assumption
  have : SearchTree.SearchTree T K r := by assumption
  exact H

theorem unfold_tree_rec (n : N.t) (l r : T.t) (s : K.t → Prop)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (H : keys_list_lt K [s, ks (T.make_tree n l r)]) :
    keys_list_lt K [s, ks l, Sets_singleton_setoid K (K.of_node n), ks r] := by
  unfold_make_tree_in_keys_list_lt_rec (fun xs => s :: xs) [ks (T.make_tree n l r)] H
  exact H

theorem unfold_tree_noop (s t : K.t → Prop) (H : keys_list_lt K [s, t]) :
    keys_list_lt K [s, t] := by
  unfold_make_tree_in_keys_list_lt H
  guard_hyp H : keys_list_lt K [s, t]
  exact H

theorem unfold_tree_missing_st (n : N.t) (l r : T.t)
    (H : keys_list_lt K [ks (T.make_tree n l r)]) : True := by
  unfold_make_tree_in_keys_list_lt H
  guard_hyp H : keys_list_lt K [ks (T.make_tree n l r)]
  trivial

theorem tree_to_maps (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t)
    (hl : Abs T K V l ml) (hr : Abs T K V r mr)
    (H : keys_list_lt K [ks l, Sets_singleton_setoid K (K.of_node n), ks r]) :
    keys_list_lt K ([ml, single n, mr].map dom) := by
  from_tree_to_map H
  guard_hyp H : keys_list_lt K ([ml, single n, mr].map dom)
  exact H

theorem tree_to_maps_rec (l : T.t) (m : K.t → Option V.t)
    (first : K.t → Option V.t) (hl : Abs T K V l m)
    (H : keys_list_lt K [dom first, ks l]) :
    keys_list_lt K ([first, m].map dom) := by
  from_tree_to_map_rec (fun ms => first :: ms) [ks l] H
  exact H

theorem tree_to_maps_missing_abs (l : T.t) (H : keys_list_lt K [ks l]) : True := by
  fail_if_success from_tree_to_map H
  guard_hyp H : keys_list_lt K [ks l]
  trivial

theorem tree_to_maps_unknown_set (s : K.t → Prop) (m : K.t → Option V.t)
    (H : keys_list_lt K [s]) : True := by
  fail_if_success from_tree_to_map H
  guard_hyp H : keys_list_lt K [s]
  trivial

theorem build_pipeline (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr) :
    keys_keys_lt K (dom (merge ml (single n))) (dom mr) := by
  build_keys_lt [ml, single n, mr]
  prove_from_keys_lt

theorem build_partial (n : N.t) (l r : T.t) (ml mr unrelated : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr) : True := by
  build_keys_lt [unrelated]
  · guard_target = keys_list_lt K ([unrelated].map dom)
    fail_if_success have _ := hs
    have : keys_list_lt K ([ml, single n, mr].map dom) := by assumption
    exact ⟨keys_keys_lt_empty_set K _, True.intro⟩
  · have : keys_list_lt K ([unrelated].map dom) := by assumption
    have : SearchTree.SearchTree T K (T.make_tree n l r) := hs
    trivial

theorem build_missing_st (m : K.t → Option V.t) : True := by
  fail_if_success build_keys_lt [m]
  trivial

theorem build_existing_order (n : N.t) (l r : T.t) (ml mr unrelated : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr)
    (old : keys_list_lt K ([unrelated].map dom)) : True ∧ True := by
  constructor
  · build_keys_lt [unrelated]
    · guard_target = keys_list_lt K ([unrelated].map dom)
      fail_if_success have _ := hs
      have : keys_list_lt K ([ml, single n, mr].map dom) := by assumption
      exact old
    · guard_target = True
      have : SearchTree.SearchTree T K (T.make_tree n l r) := hs
      trivial
  · trivial

theorem merge_expansion (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c, d].map dom)) :
    keys_list_lt K ([merge a (merge b c), d].map dom) := by
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms)
    [merge a (merge b c), d]
  guard_target = keys_list_lt K ([a, b, c, d].map dom)
  exact H

theorem merge_expansion_rec (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([d, a, b, c].map dom)) :
    keys_list_lt K ([d, merge a b, c].map dom) := by
  unfold_merge_in_keys_list_lt_rec (fun ms => d :: ms) [merge a b, c]
  exact H

theorem sublist_step2 (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c, d].map dom)) : keys_list_lt K ([b, c].map dom) := by
  prove_sublist_step2 [a] ([] : List (K.t → Option V.t)) [b, c, d] [b, c] H

theorem sublist_step1 (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c, d].map dom)) : keys_list_lt K ([b, c].map dom) := by
  prove_sublist_step1 ([] : List (K.t → Option V.t)) [a, b, c, d] [b, c] H

theorem merge_explicit (a b c d : K.t → Option V.t)
    (H : keys_list_lt K [dom d, dom a, dom b, dom c]) :
    keys_list_lt K [dom d, dom (merge a (merge b c))] := by
  unfold_merge_in_keys_list_lt_rec (fun ms => d :: ms) [merge a (merge b c)]
  guard_target = keys_list_lt K ([d, a, b, c].map dom)
  exact H

theorem merge_explicit_noop (a b : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b]) : keys_list_lt K [dom a, dom b] := by
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms) [a, b]
  guard_target = keys_list_lt K ([a, b].map dom)
  exact H

theorem sublist_step2_explicit (a b c d : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom c, dom d]) :
    keys_list_lt K [dom b, dom c] := by
  prove_sublist_step2 [a] ([] : List (K.t → Option V.t)) [b, c, d] [b, c] H

theorem sublist_step1_explicit (a b c : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom a, dom c]) :
    keys_list_lt K [dom a, dom c] := by
  prove_sublist_step1 ([] : List (K.t → Option V.t)) [a, b, a, c] [a, c] H

theorem explicit_helpers_failures (a b c : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom c]) :
    keys_list_lt K [dom a, dom b, dom c] := by
  fail_if_success prove_via_sublist
  fail_if_success unfold_merge_in_keys_list_lt_rec
    (fun ms : List (K.t → Option V.t) => ms) [merge a b, c]
  fail_if_success prove_sublist_step1 ([] : List (K.t → Option V.t)) [a, b, c] [a, c] H
  fail_if_success prove_sublist_step2 [a] ([] : List (K.t → Option V.t)) [b, c] [c, b] H
  guard_hyp H : keys_list_lt K [dom a, dom b, dom c]
  guard_target = keys_list_lt K [dom a, dom b, dom c]
  exact H

theorem via_sublist (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c, d].map dom)) : keys_list_lt K ([b, c].map dom) := by
  prove_via_sublist

theorem via_empty (a b : K.t → Option V.t)
    (H : keys_list_lt K ([a, b].map dom)) : keys_list_lt K (([] : List (K.t → Option V.t)).map dom) := by
  prove_sublist_step2 ([] : List (K.t → Option V.t)) ([] : List (K.t → Option V.t))
    [a, b] ([] : List (K.t → Option V.t)) H

theorem noncontiguous (a b c : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c].map dom)) : True := by
  have : keys_list_lt K ([a, c].map dom) → True := by
    intro _
    trivial
  fail_if_success have : keys_list_lt K ([a, c].map dom) := by prove_via_sublist
  fail_if_success have : keys_list_lt K ([c, b].map dom) := by prove_via_sublist
  trivial

theorem from_keys_partial (a b c : K.t → Option V.t) :
    (True → keys_list_lt K ([a, b, c].map dom)) → keys_keys_lt K (dom (merge a b)) (dom c) := by
  intro H
  prove_from_keys_lt
  guard_target = keys_list_lt K ([a, b, c].map dom)
  -- The source tactic deliberately leaves this arithmetic/order obligation open.
  fail_if_success prove_via_sublist
  exact H True.intro

theorem opaque_prefix_boundary (n : N.t) (l r : T.t) (pre : List (K.t → Prop))
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (H : keys_list_lt K (pre ++ [ks (T.make_tree n l r)])) : True := by
  unfold_make_tree_in_keys_list_lt_rec (fun xs => pre ++ xs) [ks (T.make_tree n l r)] H
  guard_hyp H : keys_list_lt K (pre ++ [ks (T.make_tree n l r)])
  trivial

theorem nested_build (n0 n1 : N.t) (l m r : T.t) (ml mm mr : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n0 (T.make_tree n1 l m) r))
    (hl : Abs T K V l ml) (hm : Abs T K V m mm) (hr : Abs T K V r mr) :
    keys_keys_lt K (dom (merge (merge ml (single n1)) mm)) (dom (merge (single n0) mr)) := by
  build_keys_lt [ml, single n1, mm, single n0, mr]
  prove_from_keys_lt

theorem sublist_backtracking (a b c : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, a, c].map dom)) : keys_list_lt K ([a, c].map dom) := by
  prove_via_sublist

theorem sublist_hypothesis_backtracking (a b c d : K.t → Option V.t)
    (good : keys_list_lt K ([a, b, c, d].map dom))
    (bad : keys_list_lt K ([a, c].map dom)) : keys_list_lt K ([b, c].map dom) := by
  prove_via_sublist

theorem tree_to_maps_empty (m : K.t → Option V.t) (H : keys_list_lt K []) : True := by
  from_tree_to_map H
  guard_hyp H : keys_list_lt K (([] : List (K.t → Option V.t)).map dom)
  trivial

theorem unfold_empty (H : keys_list_lt K []) : keys_list_lt K [] := by
  unfold_make_tree_in_keys_list_lt H
  exact H

theorem wrong_hypothesis (H : True) : True := by
  fail_if_success unfold_make_tree_in_keys_list_lt H
  fail_if_success from_tree_to_map H
  fail_if_success prove_via_sublist
  fail_if_success prove_from_keys_lt
  exact H

theorem merge_noop (a b : K.t → Option V.t) (H : keys_list_lt K ([a, b].map dom)) :
    keys_list_lt K ([a, b].map dom) := by
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms) [a, b]
  guard_target = keys_list_lt K ([a, b].map dom)
  exact H

def orderedAlias (xs : List (K.t → Prop)) := keys_list_lt K xs
def keysAlias (t : T.t) := SearchTree.key_set T K t
def treeAlias (n : N.t) (l r : T.t) := T.make_tree n l r
def absAlias (t : T.t) (m : K.t → Option V.t) := Abs T K V t m
def mergeAlias (m n : K.t → Option V.t) := MAP_SIG.merge K V m n

theorem transparent_wrappers (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (treeAlias T n l r))
    (hl : absAlias T K V l ml) (hr : absAlias T K V r mr)
    (H : orderedAlias K [keysAlias T K (treeAlias T n l r)]) :
    keys_keys_lt K (dom (mergeAlias K V ml (single n))) (dom mr) := by
  unfold_make_tree_in_keys_list_lt H
  from_tree_to_map H
  prove_from_keys_lt

theorem local_let_beta_wrappers (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr)
    (H : keys_list_lt K [ks (T.make_tree n l r)]) :
    keys_keys_lt K (dom (merge ml (single n))) (dom mr) := by
  let tr := T.make_tree n l r
  let pred := fun xs => keys_list_lt K xs
  change (fun f => f [ks tr]) pred at H
  unfold_make_tree_in_keys_list_lt H
  from_tree_to_map H
  let mergeFn := merge
  change keys_keys_lt K (dom ((fun f => f ml (single n)) mergeFn)) (dom mr)
  prove_from_keys_lt

open Lean Meta Elab Tactic in
private partial def withMetadata : Expr → Expr
  | .app f a => .mdata {} (.app (.mdata {} (withMetadata f)) (withMetadata a))
  | .mdata m e => .mdata m (withMetadata e)
  | .lam n t b bi => .lam n (withMetadata t) (withMetadata b) bi
  | .forallE n t b bi => .forallE n (withMetadata t) (withMetadata b) bi
  | e => .mdata {} e

open Lean Meta Elab Tactic in
elab "decorate_btree_hyp " h:ident : tactic => withMainContext do
  let e ← Term.elabTerm h none
  let goal ← (← getMainGoal).replaceLocalDeclDefEq e.fvarId! (withMetadata (← inferType e))
  replaceMainGoal [goal]

open Lean Meta Elab Tactic in
elab "decorate_btree_goal" : tactic => withMainContext do
  let goal ← getMainGoal
  replaceMainGoal [← goal.change (withMetadata (← goal.getType))]

theorem metadata_pipeline (n : N.t) (l r : T.t) (ml mr : K.t → Option V.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr)
    (H : keys_list_lt K [ks (T.make_tree n l r)]) :
    keys_keys_lt K (dom (merge ml (single n))) (dom mr) := by
  decorate_btree_hyp hs
  decorate_btree_hyp hl
  decorate_btree_hyp hr
  decorate_btree_hyp H
  unfold_make_tree_in_keys_list_lt H
  decorate_btree_hyp H
  from_tree_to_map H
  decorate_btree_hyp H
  decorate_btree_goal
  prove_from_keys_lt

theorem metadata_sublist (a b c d : K.t → Option V.t)
    (H : keys_list_lt K ([a, b, c, d].map dom)) : keys_list_lt K ([b, c].map dom) := by
  decorate_btree_hyp H
  decorate_btree_goal
  prove_via_sublist

theorem metadata_explicit_helpers (a b c d : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom c, dom d]) :
    keys_list_lt K [dom (merge b c)] := by
  decorate_btree_hyp H
  decorate_btree_goal
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms) [merge b c]
  guard_target = keys_list_lt K ([b, c].map dom)
  decorate_btree_goal
  prove_sublist_step2 [a] ([] : List (K.t → Option V.t)) [b, c, d] [b, c] H

theorem metadata_explicit_step1 (a b c : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom a, dom c]) :
    keys_list_lt K [dom a, dom c] := by
  decorate_btree_hyp H
  decorate_btree_goal
  prove_sublist_step1 ([] : List (K.t → Option V.t)) [a, b, a, c] [a, c] H

theorem aliased_explicit_helpers (a b c : K.t → Option V.t)
    (H : keys_list_lt K [dom a, dom b, dom c]) :
    keys_list_lt K [dom (merge a b), dom c] := by
  let maps := [a, b, c]
  let domainAlias := fun m => dom m
  change orderedAlias K [(fun f => f a) domainAlias, domainAlias b, domainAlias c] at H
  change orderedAlias K [domainAlias (mergeAlias K V a b), domainAlias c]
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms)
    [mergeAlias K V a b, c]
  guard_target = keys_list_lt K ([a, b, c].map dom)
  prove_sublist_step1 ([] : List (K.t → Option V.t)) maps [a, b, c] H

include V in
theorem empty_explicit_helpers (V' : VALUE_SIG.{u, a} N) (H : keys_list_lt K []) :
    keys_list_lt K [] := by
  unfold_merge_in_keys_list_lt_rec (fun ms : List (K.t → Option V.t) => ms)
    ([] : List (K.t → Option V.t))
  prove_sublist_step2 ([] : List (K.t → Option V.t)) ([] : List (K.t → Option V.t))
    ([] : List (K.t → Option V.t)) ([] : List (K.t → Option V.t)) H

open Lean Meta Elab Tactic in
elab "guard_btree_hyp_before " fact:term " before " marker:ident : tactic => withMainContext do
  let type ← Term.elabTerm fact none
  let marker ← Term.elabTerm marker none
  let limit := (← marker.fvarId!.getDecl).index
  for d in ← getLCtx do
    if d.index < limit && (← isDefEq d.type type) then return
  throwError "expected the decomposed hypothesis before the marker"

theorem decomposition_order (n : N.t) (l r : T.t) (P : Prop)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r)) (marker : P)
    (H : keys_list_lt K [ks (T.make_tree n l r)]) : P := by
  unfold_make_tree_in_keys_list_lt H
  guard_btree_hyp_before (SearchTree.SearchTree T K l) before marker
  guard_btree_hyp_before (SearchTree.SearchTree T K r) before marker
  exact marker

theorem explicit_value_dictionary (V' : VALUE_SIG.{u, a} N) (l : T.t)
    (ml : K.t → Option V.t) (ml' : K.t → Option V'.t)
    (hl : Abs T K V l ml) (hl' : Abs T K V' l ml')
    (H : keys_list_lt K [ks l]) : True := by
  fail_if_success from_tree_to_map H
  from_tree_to_map H using V
  guard_hyp H : keys_list_lt K ([ml].map dom)
  trivial

theorem goal_selects_value_dictionary (V' : VALUE_SIG.{u, a} N) (l : T.t)
    (ml : K.t → Option V.t) (ml' : K.t → Option V'.t)
    (hl : Abs T K V l ml) (hl' : Abs T K V' l ml')
    (H : keys_list_lt K [ks l]) : keys_list_lt K ([ml].map dom) := by
  from_tree_to_map H
  exact H

theorem explicit_value_dictionary_rec (V' : VALUE_SIG.{u, a} N) (l : T.t)
    (ml : K.t → Option V.t) (ml' : K.t → Option V'.t)
    (hl : Abs T K V l ml) (hl' : Abs T K V' l ml')
    (H : keys_list_lt K [ks l]) : True := by
  from_tree_to_map_rec (fun ms : List (K.t → Option V.t) => ms) [ks l] H using V
  guard_hyp H : keys_list_lt K ([ml].map dom)
  trivial

theorem explicit_value_dictionary_build (V' : VALUE_SIG.{u, a} N) (n : N.t) (l r : T.t)
    (ml mr : K.t → Option V.t) (ml' : K.t → Option V'.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (hl : Abs T K V l ml) (hr : Abs T K V r mr) (hl' : Abs T K V' l ml') : True := by
  build_keys_lt [ml, single n, mr]
  build_keys_lt [ml, single n, mr] using V
  have : keys_list_lt K ([ml, single n, mr].map dom) := by assumption
  trivial

-- Coq's wrapper fails on the empty interval; its step2 entry succeeds.
-- Lean retains the explicit map-domain dictionary and also accepts the wrapper.
theorem empty_interval_wrapper (a b : K.t → Option V.t)
    (H : keys_list_lt K ([a, b].map dom)) :
    keys_list_lt K (([] : List (K.t → Option V.t)).map dom) := by
  prove_via_sublist

theorem long_sublist (a b c : K.t → Option V.t)
    (H : keys_list_lt K ([
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a,
      a, a, a, a, a, a, a, a, a, a, b, c].map dom)) :
    keys_list_lt K ([b, c].map dom) := by
  prove_via_sublist

theorem dependent_list_proof (n : N.t) (l r : T.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r))
    (H : keys_list_lt K [ks (T.make_tree n l r)]) (dep : H = H) : True := by
  unfold_make_tree_in_keys_list_lt H
  guard_hyp H : keys_list_lt K [ks (T.make_tree n l r)]
  have : H = H := dep
  trivial

theorem dependent_search_proof (n : N.t) (l r : T.t)
    (hs : SearchTree.SearchTree T K (T.make_tree n l r)) (dep : hs = hs)
    (H : keys_list_lt K [ks (T.make_tree n l r)]) : True := by
  unfold_make_tree_in_keys_list_lt H
  guard_hyp H : keys_list_lt K [ks (T.make_tree n l r)]
  have : hs = hs := dep
  trivial

theorem dependent_map_proof (l : T.t) (ml : K.t → Option V.t)
    (hl : Abs T K V l ml) (H : keys_list_lt K [ks l]) (dep : H = H) : True := by
  fail_if_success from_tree_to_map H
  guard_hyp H : keys_list_lt K [ks l]
  exact True.intro

#print axioms build_pipeline
#print axioms nested_build
#print axioms metadata_pipeline
#print axioms via_sublist
#print axioms build_existing_order
#print axioms metadata_explicit_helpers
#print axioms aliased_explicit_helpers

end AUXLibBinaryTreeAutomationTests
