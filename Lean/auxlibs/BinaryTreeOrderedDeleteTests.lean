import AUXLib.BinaryTreeOrderedDelete
import Lean

set_option autoImplicit false

open Lean AUXLib AUXLib.BinaryTree
open AUXLib.BinaryTree.OrderedFacts

namespace BinaryTreeOrderedDeleteTests

universe u v
section Signatures
variable {Key : Type u} {Value : Type v}
variable [LT Key] [DecidableEq Key] [DecidableLT Key]
local instance : DecidableSetoid Key := DecidableSetoid.ofEq Key

def signature_tree_pre_merge_key_set :
    ∀ {K : Type u} {V : Type v} [DecidableEq K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      ∀ (tl tr : Tree K V) (q : K),
        key_set (tree_pre_merge tl tr) q ↔ key_set tl q ∨ key_set tr q :=
  @OrderedFacts.tree_pre_merge_key_set

def signature_tree_pre_merge_SearchTree :
    ∀ {K : Type u} {V : Type v} [LT K] [DecidableEq K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      ∀ (tl tr : Tree K V),
        keys_keys_lt (key_set tl) (key_set tr) →
        SearchTree tl → SearchTree tr → SearchTree (tree_pre_merge tl tr) :=
  @OrderedFacts.tree_pre_merge_SearchTree

def signature_delete_tree_kv :
    ∀ {K : Type u} {V : Type v} [LT K] [DecidableEq K] [DecidableLT K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      (∀ x : K, ¬ x < x) →
      (∀ {x y z : K}, x < y → y < z → x < z) →
      (∀ x y : K, x < y ∨ x = y ∨ y < x) →
      ∀ (tr : Tree K V) (k : K), SearchTree tr → ∀ (q : K) (w : V),
        tree_kv (delete k tr) q w ↔ q ≠ k ∧ tree_kv tr q w :=
  @OrderedFacts.delete_tree_kv

def signature_delete_key_set :
    ∀ {K : Type u} {V : Type v} [LT K] [DecidableEq K] [DecidableLT K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      (∀ x : K, ¬ x < x) →
      (∀ {x y z : K}, x < y → y < z → x < z) →
      (∀ x y : K, x < y ∨ x = y ∨ y < x) →
      ∀ (tr : Tree K V) (k : K), SearchTree tr → ∀ q : K,
        key_set (delete k tr) q ↔ q ≠ k ∧ key_set tr q :=
  @OrderedFacts.delete_key_set

def signature_delete_SearchTree :
    ∀ {K : Type u} {V : Type v} [LT K] [DecidableEq K] [DecidableLT K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      (∀ x : K, ¬ x < x) →
      (∀ {x y z : K}, x < y → y < z → x < z) →
      (∀ x y : K, x < y ∨ x = y ∨ y < x) →
      ∀ (tr : Tree K V) (k : K), SearchTree tr → SearchTree (delete k tr) :=
  @OrderedFacts.delete_SearchTree

def signature_delete_Abs :
    ∀ {K : Type u} {V : Type v} [LT K] [DecidableEq K] [DecidableLT K],
      letI : DecidableSetoid K := DecidableSetoid.ofEq K
      (∀ x : K, ¬ x < x) →
      (∀ {x y z : K}, x < y → y < z → x < z) →
      (∀ x y : K, x < y ∨ x = y ∨ y < x) →
      ∀ (tr : Tree K V) (m : Mapping K V) (k : K),
        SearchTree tr → Abs tr m → Abs (delete k tr) (Map.delete k m) :=
  @OrderedFacts.delete_Abs
end Signatures

-- A finite, nonnumeric key type: neither arithmetic nor an Int embedding is
-- used to establish its ordering laws. Values are strings, not machine data.
private inductive Symbol where
  | low | middle | high
  deriving DecidableEq

private def symbolLt : Symbol → Symbol → Prop
  | .low, .middle => True
  | .low, .high => True
  | .middle, .high => True
  | _, _ => False

private instance : LT Symbol := ⟨symbolLt⟩
private instance : DecidableLT Symbol := by
  intro a b
  cases a <;> cases b <;>
    first | exact .isTrue True.intro | exact .isFalse (fun h => h)
private instance : DecidableSetoid Symbol := DecidableSetoid.ofEq Symbol

private theorem symbol_irrefl : ∀ x : Symbol, ¬ x < x := by
  intro x
  cases x <;> decide

private theorem symbol_trans : ∀ {x y z : Symbol}, x < y → y < z → x < z := by
  intro x y z
  cases x <;> cases y <;> cases z <;> decide

private theorem symbol_total : ∀ x y : Symbol, x < y ∨ x = y ∨ y < x := by
  intro x y
  cases x <;> cases y <;> decide

private def sample : Tree Symbol String :=
  .make_tree (.make_tree .empty .low "left" .empty) .middle "root"
    (.make_tree .empty .high "right" .empty)

private def sampleMap : Mapping Symbol String
  | .low => some "left"
  | .middle => some "root"
  | .high => some "right"

private theorem sample_abs : Abs sample sampleMap := by
  intro q w
  cases q <;> simp [sampleMap, sample, tree_kv, setoidEq_iff, eq_comm]

private theorem sample_ordered : SearchTree sample := by
  simp only [sample, SearchTree, keys_key_lt, key_keys_lt, key_set,
    empty_set, set_union, Sets_singleton_setoid, setoidEq_iff]
  constructor
  · intro q hq
    rcases hq with hq | hq | hq
    · exact hq.elim
    · subst q; trivial
    · exact hq.elim
  constructor
  · intro q hq
    rcases hq with hq | hq | hq
    · exact hq.elim
    · subst q; trivial
    · exact hq.elim
  constructor <;> exact ⟨fun _ h => h.elim, fun _ h => h.elim, trivial, trivial⟩

-- The exact shape protects the original pre-merge algorithm: deletion does
-- not replace the root with a successor or predecessor and then recurse.
theorem noninteger_root_delete_shape :
    delete Symbol.middle sample =
      .make_tree .empty .low "left" (.make_tree .empty .high "right" .empty) := rfl

theorem noninteger_left_delete_shape :
    delete Symbol.low sample =
      .make_tree .empty .middle "root" (.make_tree .empty .high "right" .empty) := rfl

theorem noninteger_right_delete_shape :
    delete Symbol.high sample =
      .make_tree (.make_tree .empty .low "left" .empty) .middle "root" .empty := rfl

theorem noninteger_delete_ordered : SearchTree (delete Symbol.middle sample) :=
  OrderedFacts.delete_SearchTree symbol_irrefl (@symbol_trans) symbol_total
    sample .middle sample_ordered

theorem noninteger_delete_membership (q : Symbol) (w : String) :
    tree_kv (delete Symbol.middle sample) q w ↔
      q ≠ .middle ∧ tree_kv sample q w :=
  OrderedFacts.delete_tree_kv symbol_irrefl (@symbol_trans) symbol_total
    sample .middle sample_ordered q w

theorem noninteger_delete_key_set (q : Symbol) :
    key_set (delete Symbol.middle sample) q ↔ q ≠ .middle ∧ key_set sample q :=
  OrderedFacts.delete_key_set symbol_irrefl (@symbol_trans) symbol_total
    sample .middle sample_ordered q

theorem noninteger_delete_map :
    Abs (delete Symbol.middle sample) (Map.delete Symbol.middle sampleMap) :=
  OrderedFacts.delete_Abs symbol_irrefl (@symbol_trans) symbol_total
    sample sampleMap .middle sample_ordered sample_abs

end BinaryTreeOrderedDeleteTests

run_cmd do
  let sourceNames := #[``OrderedFacts.tree_pre_merge_key_set,
    ``OrderedFacts.tree_pre_merge_SearchTree, ``OrderedFacts.delete_tree_kv,
    ``OrderedFacts.delete_key_set, ``OrderedFacts.delete_SearchTree, ``OrderedFacts.delete_Abs]
  let signatureNames := #[``BinaryTreeOrderedDeleteTests.signature_tree_pre_merge_key_set,
    ``BinaryTreeOrderedDeleteTests.signature_tree_pre_merge_SearchTree,
    ``BinaryTreeOrderedDeleteTests.signature_delete_tree_kv,
    ``BinaryTreeOrderedDeleteTests.signature_delete_key_set,
    ``BinaryTreeOrderedDeleteTests.signature_delete_SearchTree,
    ``BinaryTreeOrderedDeleteTests.signature_delete_Abs]
  let behaviorNames := #[``BinaryTreeOrderedDeleteTests.noninteger_root_delete_shape,
    ``BinaryTreeOrderedDeleteTests.noninteger_left_delete_shape,
    ``BinaryTreeOrderedDeleteTests.noninteger_right_delete_shape,
    ``BinaryTreeOrderedDeleteTests.noninteger_delete_ordered,
    ``BinaryTreeOrderedDeleteTests.noninteger_delete_membership,
    ``BinaryTreeOrderedDeleteTests.noninteger_delete_key_set,
    ``BinaryTreeOrderedDeleteTests.noninteger_delete_map]
  let env ← getEnv
  unless sourceNames.size = 6 && sourceNames.toList.eraseDups.length = 6 &&
      signatureNames.size = 6 && signatureNames.toList.eraseDups.length = 6 &&
      behaviorNames.size = 7 && behaviorNames.toList.eraseDups.length = 7 do
    throwError "incomplete or duplicated ordered-delete manifest"
  for name in sourceNames ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing ordered-delete theorem: {name}"
  for name in signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete ordered-delete signature: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`AUXLib.BinaryTree.OrderedFacts).isPrefixOf publicName
    let isTest := (`BinaryTreeOrderedDeleteTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "ordered-delete source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 6 && testCount ≥ 13 do
    throwError "incomplete ordered-delete strict scan"
  logInfo m!"Ordered delete: six complete signatures, seven non-Int regressions; {sourceCount} source/private and {testCount} test declarations checked"
