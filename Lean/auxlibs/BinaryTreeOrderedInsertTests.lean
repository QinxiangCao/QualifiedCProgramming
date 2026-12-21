import AUXLib.BinaryTreeOrderedInsert
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

open AUXLib AUXLib.BinaryTree AUXLib.BinaryTree.OrderedFacts
open Lean Elab Command

namespace BinaryTreeOrderedInsertTests

universe u v

local instance nativeEqSetoid {Key : Type u} [DecidableEq Key] : DecidableSetoid Key :=
  DecidableSetoid.ofEq Key

def signature_key_set :
    {Key : Type u} → {Value : Type v} → [LT Key] → [DecidableEq Key] → [DecidableLT Key] →
    (k : Key) → (v : Value) → (tr : Tree Key Value) → (q : Key) →
    (key_set (insert k v tr) q ↔ q = k ∨ key_set tr q) := @OrderedFacts.insert_key_set

def signature_search_tree :
    {Key : Type u} → {Value : Type v} → [LT Key] → [DecidableEq Key] → [DecidableLT Key] →
    (∀ a : Key, ¬ a < a) →
    (∀ {a b c : Key}, a < b → b < c → a < c) →
    (∀ a b : Key, a < b ∨ a = b ∨ b < a) →
    (tr : Tree Key Value) → (k : Key) → (v : Value) → SearchTree tr →
    SearchTree (insert k v tr) := @OrderedFacts.insert_SearchTree

def signature_tree_kv :
    {Key : Type u} → {Value : Type v} → [LT Key] → [DecidableEq Key] → [DecidableLT Key] →
    (∀ a : Key, ¬ a < a) →
    (∀ {a b c : Key}, a < b → b < c → a < c) →
    (∀ a b : Key, a < b ∨ a = b ∨ b < a) →
    (tr : Tree Key Value) → (k : Key) → (v : Value) → SearchTree tr →
    (q : Key) → (w : Value) →
    (tree_kv (insert k v tr) q w ↔ (q = k ∧ w = v) ∨ (q ≠ k ∧ tree_kv tr q w)) :=
  @OrderedFacts.insert_tree_kv

def signature_abs :
    {Key : Type u} → {Value : Type v} → [LT Key] → [DecidableEq Key] → [DecidableLT Key] →
    (∀ a : Key, ¬ a < a) →
    (∀ {a b c : Key}, a < b → b < c → a < c) →
    (∀ a b : Key, a < b ∨ a = b ∨ b < a) →
    (tr : Tree Key Value) → (m : Mapping Key Value) → (k : Key) → (v : Value) →
    SearchTree tr → Abs tr m → Abs (insert k v tr) (Map.insert k v m) :=
  @OrderedFacts.insert_Abs

inductive Label where
  | first | middle | last
  deriving DecidableEq

private def ascending : Label → Label → Prop
  | .first, .middle => True
  | .first, .last => True
  | .middle, .last => True
  | _, _ => False

private def ascendingDecidable : DecidableRel ascending := by
  intro a b
  cases a <;> cases b <;>
    first | exact .isTrue True.intro | exact .isFalse (fun h => h)

private theorem ascending_irrefl : ∀ a, ¬ ascending a a := by
  intro a
  cases a <;> simp [ascending]

private theorem ascending_trans : ∀ {a b c}, ascending a b → ascending b c → ascending a c := by
  intro a b c hab hbc
  cases a <;> cases b <;> cases c <;> simp_all [ascending]

private theorem ascending_total : ∀ a b, ascending a b ∨ a = b ∨ ascending b a := by
  intro a b
  cases a <;> cases b <;> simp [ascending]

private def descending (a b : Label) : Prop := ascending b a

private theorem descending_irrefl : ∀ a, ¬ descending a a := ascending_irrefl

private theorem descending_trans : ∀ {a b c}, descending a b → descending b c → descending a c :=
  fun hab hbc => ascending_trans hbc hab

private theorem descending_total : ∀ a b, descending a b ∨ a = b ∨ descending b a := by
  intro a b
  rcases ascending_total b a with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h)

namespace Forward

local instance : LT Label := ⟨ascending⟩
local instance : DecidableLT Label := ascendingDecidable

def original : Tree Label String := insert .middle "old" .empty

theorem insert_left_shape : insert .first "new" original =
    .make_tree (.make_tree .empty .first "new" .empty) .middle "old" .empty := rfl

theorem overwrite_root_shape : insert .middle "new" original =
    .make_tree .empty .middle "new" .empty := rfl

theorem original_search : SearchTree original :=
  OrderedFacts.insert_SearchTree ascending_irrefl ascending_trans ascending_total
    .empty .middle "old" SearchTree_empty

theorem insert_preserves_search : SearchTree (insert .first "new" original) :=
  OrderedFacts.insert_SearchTree ascending_irrefl ascending_trans ascending_total
    original .first "new" original_search

theorem overwrite_kv : tree_kv (insert .middle "new" original) .middle "new" :=
  (OrderedFacts.insert_tree_kv ascending_irrefl ascending_trans ascending_total
    original .middle "new" original_search .middle "new").mpr (Or.inl ⟨rfl, rfl⟩)

theorem original_abs : Abs original (Map.insert .middle "old" Map.empty) :=
  OrderedFacts.insert_Abs ascending_irrefl ascending_trans ascending_total
    .empty Map.empty .middle "old" SearchTree_empty Abs_empty

theorem insert_preserves_abs : Abs (insert .first "new" original)
    (Map.insert .first "new" (Map.insert .middle "old" Map.empty)) :=
  OrderedFacts.insert_Abs ascending_irrefl ascending_trans ascending_total
    original (Map.insert .middle "old" Map.empty) .first "new" original_search original_abs

theorem inserted_key_present : key_set (insert .first "new" original) .first :=
  (OrderedFacts.insert_key_set .first "new" original .first).mpr (Or.inl rfl)

end Forward

namespace Reverse

local instance : LT Label := ⟨descending⟩
local instance : DecidableLT Label := fun a b => ascendingDecidable b a

def original : Tree Label String := insert .middle "old" .empty

theorem insert_right_shape : insert .first "new" original =
    .make_tree .empty .middle "old" (.make_tree .empty .first "new" .empty) := rfl

theorem overwrite_root_shape : insert .middle "new" original =
    .make_tree .empty .middle "new" .empty := rfl

theorem original_search : SearchTree original :=
  OrderedFacts.insert_SearchTree descending_irrefl descending_trans descending_total
    .empty .middle "old" SearchTree_empty

theorem insert_preserves_search : SearchTree (insert .first "new" original) :=
  OrderedFacts.insert_SearchTree descending_irrefl descending_trans descending_total
    original .first "new" original_search

theorem overwrite_kv : tree_kv (insert .middle "new" original) .middle "new" :=
  (OrderedFacts.insert_tree_kv descending_irrefl descending_trans descending_total
    original .middle "new" original_search .middle "new").mpr (Or.inl ⟨rfl, rfl⟩)

theorem original_abs : Abs original (Map.insert .middle "old" Map.empty) :=
  OrderedFacts.insert_Abs descending_irrefl descending_trans descending_total
    .empty Map.empty .middle "old" SearchTree_empty Abs_empty

theorem insert_preserves_abs : Abs (insert .first "new" original)
    (Map.insert .first "new" (Map.insert .middle "old" Map.empty)) :=
  OrderedFacts.insert_Abs descending_irrefl descending_trans descending_total
    original (Map.insert .middle "old" Map.empty) .first "new" original_search original_abs

theorem inserted_key_present : key_set (insert .first "new" original) .first :=
  (OrderedFacts.insert_key_set .first "new" original .first).mpr (Or.inl rfl)

end Reverse
end BinaryTreeOrderedInsertTests

run_cmd do
  let sourceNames := #[``OrderedFacts.insert_key_set, ``OrderedFacts.insert_SearchTree,
    ``OrderedFacts.insert_tree_kv, ``OrderedFacts.insert_Abs,
    ``OrderedFacts.setoidEq_iff, ``OrderedFacts.setoidNe_iff,
    ``OrderedFacts.order_asymm, ``OrderedFacts.order_ne]
  let signatureNames := #[``BinaryTreeOrderedInsertTests.signature_key_set,
    ``BinaryTreeOrderedInsertTests.signature_search_tree,
    ``BinaryTreeOrderedInsertTests.signature_tree_kv,
    ``BinaryTreeOrderedInsertTests.signature_abs]
  let behaviorNames := #[
    ``BinaryTreeOrderedInsertTests.Forward.insert_left_shape,
    ``BinaryTreeOrderedInsertTests.Forward.overwrite_root_shape,
    ``BinaryTreeOrderedInsertTests.Forward.original_search,
    ``BinaryTreeOrderedInsertTests.Forward.insert_preserves_search,
    ``BinaryTreeOrderedInsertTests.Forward.overwrite_kv,
    ``BinaryTreeOrderedInsertTests.Forward.original_abs,
    ``BinaryTreeOrderedInsertTests.Forward.insert_preserves_abs,
    ``BinaryTreeOrderedInsertTests.Forward.inserted_key_present,
    ``BinaryTreeOrderedInsertTests.Reverse.insert_right_shape,
    ``BinaryTreeOrderedInsertTests.Reverse.overwrite_root_shape,
    ``BinaryTreeOrderedInsertTests.Reverse.original_search,
    ``BinaryTreeOrderedInsertTests.Reverse.insert_preserves_search,
    ``BinaryTreeOrderedInsertTests.Reverse.overwrite_kv,
    ``BinaryTreeOrderedInsertTests.Reverse.original_abs,
    ``BinaryTreeOrderedInsertTests.Reverse.insert_preserves_abs,
    ``BinaryTreeOrderedInsertTests.Reverse.inserted_key_present]
  let env ← getEnv
  for name in signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing ordered insert signature: {name}"
  for name in sourceNames ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing ordered insert source/behavior theorem: {name}"
  unless behaviorNames.size = 16 && behaviorNames.toList.eraseDups.length = 16 do
    throwError "ordered insert must retain all sixteen distinct behavior roots"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`AUXLib.BinaryTree.OrderedFacts).isPrefixOf publicName
    let isTest := (`BinaryTreeOrderedInsertTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "ordered insert source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 9 && testCount ≥ 20 do
    throwError "incomplete ordered insert audit: source={sourceCount}, tests={testCount}"
  logInfo m!"Ordered insert: four complete signatures and sixteen non-Int forward/reverse behavior roots; {sourceCount} source and {testCount} test/private declarations audited without new axioms or sorryAx"
