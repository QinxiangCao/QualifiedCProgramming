import AUXLib.BinaryTreePredecessor
import Lean

set_option autoImplicit false

open Lean AUXLib AUXLib.BinaryTree
open AUXLib.BinaryTree.OrderedFacts AUXLib.BinaryTree.Paths

namespace BinaryTreePredecessorTests
universe u v
section Signatures
variable {K : Type u} {V : Type v} [DecidableEq K]
local instance : DecidableSetoid K := DecidableSetoid.ofEq K

def signature_split :
    ∀ (tl : Tree K V) (k : K) (v : V) (tr : Tree K V) (q : K) (w : V),
      let res := find_pre tl k v tr
      tree_kv (.make_tree tl k v tr) q w ↔
        tree_kv (combine_tree res.pt res.l_tree) q w ∨ (q = res.k ∧ w = res.v) :=
  PredecessorFacts.find_pre_tree_kv_split

def signature_key_mem :
    ∀ (tl : Tree K V) (k : K) (v : V) (tr : Tree K V),
      let res := find_pre tl k v tr
      tree_kv (.make_tree tl k v tr) res.k res.v :=
  PredecessorFacts.find_pre_key_mem

def signature_remaining_subset :
    ∀ (tl : Tree K V) (k : K) (v : V) (tr : Tree K V) (q : K),
      let res := find_pre tl k v tr
      key_set (combine_tree res.pt res.l_tree) q → key_set (.make_tree tl k v tr) q :=
  PredecessorFacts.find_pre_remaining_key_subset

variable [LT K]

def signature_remaining_SearchTree :
    ∀ (tl : Tree K V) (k : K) (v : V) (tr : Tree K V),
      SearchTree (.make_tree tl k v tr) →
      let res := find_pre tl k v tr
      SearchTree (combine_tree res.pt res.l_tree) :=
  PredecessorFacts.find_pre_remaining_SearchTree

def signature_remaining_lt_key :
    (∀ {x y z : K}, x < y → y < z → x < z) →
    ∀ (tl : Tree K V) (k : K) (v : V) (tr : Tree K V),
      SearchTree (.make_tree tl k v tr) →
      let res := find_pre tl k v tr
      keys_key_lt (key_set (combine_tree res.pt res.l_tree)) res.k :=
  PredecessorFacts.find_pre_remaining_lt_key

variable [DecidableLT K]

def signature_delete_tree_kv :
    (∀ {x y z : K}, x < y → y < z → x < z) →
    (∀ x : K, ¬ x < x) → (∀ x y : K, x < y ∨ x = y ∨ y < x) →
    ∀ (tr : Tree K V) (x q : K) (w : V), SearchTree tr →
      (tree_kv (tree_delete' x tr) q w ↔ q ≠ x ∧ tree_kv tr q w) :=
  fun htrans hirr htotal => PredecessorFacts.tree_delete'_tree_kv htrans hirr htotal

def signature_delete_key_set :
    (∀ {x y z : K}, x < y → y < z → x < z) →
    (∀ x : K, ¬ x < x) → (∀ x y : K, x < y ∨ x = y ∨ y < x) →
    ∀ (tr : Tree K V) (x q : K), SearchTree tr →
      (key_set (tree_delete' x tr) q ↔ q ≠ x ∧ key_set tr q) :=
  fun htrans hirr htotal => PredecessorFacts.tree_delete'_key_set htrans hirr htotal

def signature_delete_SearchTree :
    (∀ {x y z : K}, x < y → y < z → x < z) →
    (∀ x : K, ¬ x < x) → (∀ x y : K, x < y ∨ x = y ∨ y < x) →
    ∀ (tr : Tree K V) (x : K), SearchTree tr → SearchTree (tree_delete' x tr) :=
  fun htrans hirr htotal => PredecessorFacts.delete'_SearchTree htrans hirr htotal

def signature_delete_Abs :
    (∀ {x y z : K}, x < y → y < z → x < z) →
    (∀ x : K, ¬ x < x) → (∀ x y : K, x < y ∨ x = y ∨ y < x) →
    ∀ (tr : Tree K V) (m : Mapping K V) (x : K),
      SearchTree tr → Abs tr m → Abs (tree_delete' x tr) (Map.delete x m) :=
  fun htrans hirr htotal => PredecessorFacts.delete'_Abs htrans hirr htotal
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

-- Exact shapes and real finite maps exercise the actual predecessor algorithm.
theorem noninteger_root_delete_shape :
    tree_delete' Symbol.middle sample =
      .make_tree .empty .low "left" (.make_tree .empty .high "right" .empty) := rfl

theorem noninteger_left_delete_shape :
    tree_delete' Symbol.low sample =
      .make_tree .empty .middle "root" (.make_tree .empty .high "right" .empty) := rfl

theorem noninteger_right_delete_shape :
    tree_delete' Symbol.high sample =
      .make_tree (.make_tree .empty .low "left" .empty) .middle "root" .empty := rfl

theorem noninteger_delete_ordered : SearchTree (tree_delete' Symbol.middle sample) :=
  PredecessorFacts.delete'_SearchTree (@symbol_trans) symbol_irrefl symbol_total
    sample .middle sample_ordered

theorem noninteger_delete_membership (q : Symbol) (w : String) :
    tree_kv (tree_delete' Symbol.middle sample) q w ↔
      q ≠ .middle ∧ tree_kv sample q w :=
  PredecessorFacts.tree_delete'_tree_kv (@symbol_trans) symbol_irrefl symbol_total
    sample .middle q w sample_ordered

theorem noninteger_delete_key_set (q : Symbol) :
    key_set (tree_delete' Symbol.middle sample) q ↔ q ≠ .middle ∧ key_set sample q :=
  PredecessorFacts.tree_delete'_key_set (@symbol_trans) symbol_irrefl symbol_total
    sample .middle q sample_ordered

theorem noninteger_delete_map :
    Abs (tree_delete' Symbol.middle sample) (Map.delete Symbol.middle sampleMap) :=
  PredecessorFacts.delete'_Abs (@symbol_trans) symbol_irrefl symbol_total
    sample sampleMap .middle sample_ordered sample_abs


private def deepSample : Tree Symbol String :=
  .make_tree (.make_tree .empty .low "left"
    (.make_tree .empty .middle "predecessor" .empty)) .high "root" .empty

theorem deep_predecessor_delete_shape :
    tree_delete' Symbol.high deepSample =
      .make_tree (.make_tree .empty .low "left" .empty)
        .middle "predecessor" .empty := rfl

theorem deep_predecessor_result :
    find_pre (.empty : Tree Symbol String) .low "left"
      (.make_tree .empty .middle "predecessor" .empty) =
    ⟨[RH .low "left" .empty], .middle, "predecessor", .empty⟩ := rfl

end BinaryTreePredecessorTests

run_cmd do
  let sourceNames := #[``PredecessorFacts.find_pre_tree_kv_split,
    ``PredecessorFacts.find_pre_key_mem,
    ``PredecessorFacts.find_pre_remaining_key_subset,
    ``PredecessorFacts.find_pre_remaining_SearchTree,
    ``PredecessorFacts.find_pre_remaining_lt_key,
    ``PredecessorFacts.tree_delete'_tree_kv,
    ``PredecessorFacts.tree_delete'_key_set,
    ``PredecessorFacts.delete'_SearchTree,
    ``PredecessorFacts.delete'_Abs]
  let signatureNames := #[``BinaryTreePredecessorTests.signature_split,
    ``BinaryTreePredecessorTests.signature_key_mem,
    ``BinaryTreePredecessorTests.signature_remaining_subset,
    ``BinaryTreePredecessorTests.signature_remaining_SearchTree,
    ``BinaryTreePredecessorTests.signature_remaining_lt_key,
    ``BinaryTreePredecessorTests.signature_delete_tree_kv,
    ``BinaryTreePredecessorTests.signature_delete_key_set,
    ``BinaryTreePredecessorTests.signature_delete_SearchTree,
    ``BinaryTreePredecessorTests.signature_delete_Abs]
  let behaviorNames := #[``BinaryTreePredecessorTests.noninteger_root_delete_shape,
    ``BinaryTreePredecessorTests.noninteger_left_delete_shape,
    ``BinaryTreePredecessorTests.noninteger_right_delete_shape,
    ``BinaryTreePredecessorTests.noninteger_delete_ordered,
    ``BinaryTreePredecessorTests.noninteger_delete_membership,
    ``BinaryTreePredecessorTests.noninteger_delete_key_set,
    ``BinaryTreePredecessorTests.noninteger_delete_map,
    ``BinaryTreePredecessorTests.deep_predecessor_delete_shape,
    ``BinaryTreePredecessorTests.deep_predecessor_result]
  let env ← getEnv
  unless sourceNames.size = 9 && sourceNames.toList.eraseDups.length = 9 &&
      signatureNames.size = 9 && signatureNames.toList.eraseDups.length = 9 &&
      behaviorNames.size = 9 && behaviorNames.toList.eraseDups.length = 9 do
    throwError "incomplete or duplicated predecessor manifest"
  for name in sourceNames ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing predecessor theorem: {name}"
  for name in signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete predecessor signature: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let isSource := (`AUXLib.BinaryTree.Paths.PredecessorFacts).isPrefixOf publicName
    let isTest := (`BinaryTreePredecessorTests).isPrefixOf publicName
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "predecessor source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 9 && testCount ≥ 18 do
    throwError "incomplete predecessor strict scan"
  logInfo m!"Predecessor: nine complete signatures, nine non-Int regressions; {sourceCount} source/private and {testCount} test declarations checked"
