import AUXLib.BinaryTreePredecessorSetFacts
import Lean

set_option autoImplicit false

open Lean AUXLib AUXLib.BinaryTree AUXLib.BinaryTree.Paths
open AUXLib.BinaryTree.Paths.PredecessorFacts

namespace BinaryTreePredecessorSetFactsTests

universe u v
section Signatures
variable {Key : Type u} {Value : Type v} [DecidableEq Key] [LT Key] [DecidableLT Key]
local instance : DecidableSetoid Key := DecidableSetoid.ofEq Key

def signature_keys_inclusion_lt1 : ∀ (ks1 ks2 : KeySet Key) (k : Key),
    (∀ q, ks1 q → ks2 q) → keys_key_lt ks2 k → keys_key_lt ks1 k :=
  keys_inclusion_lt1

def signature_keys_inclusion_lt2 : ∀ (ks1 ks2 : KeySet Key) (k : Key),
    (∀ q, ks1 q → ks2 q) → key_keys_lt k ks2 → key_keys_lt k ks1 :=
  keys_inclusion_lt2

def signature_make_tree_keys_include : ∀ (k : Key) (v : Value) (l r l' r' : Tree Key Value),
    (∀ q, key_set l q → key_set l' q) → (∀ q, key_set r q → key_set r' q) →
    ∀ q, key_set (.make_tree l k v r) q → key_set (.make_tree l' k v r') q :=
  make_tree_keys_include

def signature_key_set_combine_tree_app : ∀ (pt : partial_tree Key Value)
    (tr : Tree Key Value) (k : Key) (v : Value) (tr' : Tree Key Value),
    set_equiv (key_set (combine_tree (pt ++ [RH k v tr']) tr))
      (set_union (set_union (key_set (combine_tree pt tr)) (Sets_singleton_setoid k))
        (key_set tr')) := key_set_combine_tree_app

def signature_key_set_combine_tree_find_pre : ∀ (l : Tree Key Value) (k : Key)
    (v : Value) (r : Tree Key Value),
    let res := find_pre l k v r
    set_equiv (set_union (key_set (combine_tree res.pt res.l_tree)) (Sets_singleton_setoid res.k))
      (set_union (set_union (key_set l) (key_set r)) (Sets_singleton_setoid k)) :=
  key_set_combine_tree_find_pre

def signature_delete_keys_include : ∀ (x : Key) (tr : Tree Key Value),
    SearchTree tr → ∀ q, key_set (tree_delete' x tr) q → key_set tr q :=
  delete_keys_include

def signature_key_set_in_root : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value), key_set (.make_tree l k v r) k := key_set_in_root

def signature_pre_key_subset_tree : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value), SearchTree (.make_tree l k v r) →
    key_set (.make_tree l k v r) (find_pre l k v r).k := pre_key_subset_tree

def signature_pre_key_lt_root : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (root : Key) (rootValue : Value) (sibling : Tree Key Value),
    SearchTree (.make_tree (.make_tree l k v r) root rootValue sibling) →
    (find_pre l k v r).k < root := pre_key_lt_root

def signature_pre_key_gt_root : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (root : Key) (rootValue : Value) (sibling : Tree Key Value),
    SearchTree (.make_tree sibling root rootValue (.make_tree l k v r)) →
    root < (find_pre l k v r).k := pre_key_gt_root

def signature_pre_key_gt_left_tr_key :
    (∀ {x y z : Key}, x < y → y < z → x < z) →
    ∀ (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value),
    SearchTree (.make_tree l k v r) →
    keys_key_lt (key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree))
      (find_pre l k v r).k := pre_key_gt_left_tr_key

def signature_rt_key_lt_combine_pre : ∀ (root : Key) (rootValue : Value)
    (sibling : Tree Key Value) (k : Key) (v : Value) (l r : Tree Key Value),
    SearchTree (.make_tree sibling root rootValue (.make_tree l k v r)) →
    key_keys_lt root
      (key_set (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree)) :=
  rt_key_lt_combine_pre

def signature_searchtree_pre_combine : ∀ (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value), SearchTree (.make_tree l k v r) →
    SearchTree (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) :=
  searchtree_pre_combine

end Signatures

private inductive Label where
  | small | middle | large
  deriving DecidableEq

private def rank : Label → Nat
  | .small => 0
  | .middle => 1
  | .large => 2

private instance : LT Label := ⟨fun a b => rank a < rank b⟩
private instance : DecidableLT Label := fun a b => inferInstanceAs (Decidable (rank a < rank b))
private instance : DecidableSetoid Label := DecidableSetoid.ofEq Label

private theorem label_trans {x y z : Label} (hxy : x < y) (hyz : y < z) : x < z :=
  Nat.lt_trans hxy hyz

private def leaf (k : Label) (v : String) : Tree Label String := .make_tree .empty k v .empty
private def sample : Tree Label String := .make_tree (leaf .small "s") .middle "m" (leaf .large "l")

private theorem leaf_ordered (k : Label) (v : String) : SearchTree (leaf k v) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, True.intro, True.intro⟩

private theorem sample_ordered : SearchTree sample := by
  refine ⟨?_, ?_, leaf_ordered .small "s", leaf_ordered .large "l"⟩
  · intro q hq
    rcases hq with hfalse | heq | hfalse
    · exact hfalse.elim
    · have heq' : q = .small := heq
      subst q
      exact (by decide : 0 < 1)
    · exact hfalse.elim
  · intro q hq
    rcases hq with hfalse | heq | hfalse
    · exact hfalse.elim
    · have heq' : q = .large := heq
      subst q
      exact (by decide : 1 < 2)
    · exact hfalse.elim

theorem finite_predecessor_shape :
    (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).k = .large ∧
    (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).v = "l" ∧
    combine_tree (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).pt
      (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).l_tree =
      .make_tree (leaf .small "s") .middle "m" .empty := ⟨rfl, rfl, rfl⟩

theorem finite_predecessor_partition :
    let res := find_pre (leaf .small "s") .middle "m" (leaf .large "l")
    set_equiv (set_union (key_set (combine_tree res.pt res.l_tree)) (Sets_singleton_setoid res.k))
      (set_union (set_union (key_set (leaf .small "s")) (key_set (leaf .large "l")))
        (Sets_singleton_setoid .middle)) :=
  key_set_combine_tree_find_pre (leaf .small "s") .middle "m" (leaf .large "l")

theorem finite_predecessor_member :
    key_set sample (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).k :=
  pre_key_subset_tree (leaf .small "s") .middle "m" (leaf .large "l") sample_ordered

theorem finite_remainder_ordered :
    SearchTree (combine_tree (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).pt
      (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).l_tree) :=
  searchtree_pre_combine (leaf .small "s") .middle "m" (leaf .large "l") sample_ordered

theorem finite_remainder_below_predecessor :
    keys_key_lt
      (key_set (combine_tree (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).pt
        (find_pre (leaf .small "s") .middle "m" (leaf .large "l")).l_tree)) .large :=
  pre_key_gt_left_tr_key label_trans (leaf .small "s") .middle "m" (leaf .large "l") sample_ordered

theorem finite_delete_inclusion : ∀ q,
    key_set (tree_delete' .middle sample) q → key_set sample q :=
  delete_keys_include .middle sample sample_ordered

end BinaryTreePredecessorSetFactsTests

open Lean Elab Command in
run_cmd do
  let base := `AUXLib.BinaryTree.Paths.PredecessorFacts
  let names := #[`keys_inclusion_lt1, `keys_inclusion_lt2, `make_tree_keys_include,
    `key_set_combine_tree_app, `key_set_combine_tree_find_pre, `delete_keys_include,
    `key_set_in_root, `pre_key_subset_tree, `pre_key_lt_root, `pre_key_gt_root,
    `pre_key_gt_left_tr_key, `rt_key_lt_combine_pre, `searchtree_pre_combine]
  let behaviors := #[``BinaryTreePredecessorSetFactsTests.finite_predecessor_shape,
    ``BinaryTreePredecessorSetFactsTests.finite_predecessor_partition,
    ``BinaryTreePredecessorSetFactsTests.finite_predecessor_member,
    ``BinaryTreePredecessorSetFactsTests.finite_remainder_ordered,
    ``BinaryTreePredecessorSetFactsTests.finite_remainder_below_predecessor,
    ``BinaryTreePredecessorSetFactsTests.finite_delete_inclusion]
  unless names.size = 13 && names.toList.eraseDups.length = 13 &&
      behaviors.size = 6 && behaviors.toList.eraseDups.length = 6 do
    throwError "incomplete predecessor set facts manifest"
  let env ← getEnv
  for name in names do
    match env.find? (base ++ name) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing predecessor set theorem {name}"
    let signature := `BinaryTreePredecessorSetFactsTests ++ Name.mkSimple ("signature_" ++ name.toString)
    match env.find? signature with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete predecessor set signature {signature}"
  for name in behaviors do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing predecessor set behavior {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    let isSource := base.isPrefixOf n
    let isTest := (`BinaryTreePredecessorSetFactsTests).isPrefixOf n
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "source/test axiom in predecessor set facts: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 22 && testCount ≥ 19 do
    throwError "incomplete predecessor set facts strict scan"
  logInfo m!"Predecessor set facts: 13 full signatures, six finite Label/String behaviors; {sourceCount} source/private and {testCount} test declarations audited"
