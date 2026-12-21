import AUXLib.BinaryTreePredecessorValueFacts
import BinaryTreePredecessorTests
import Lean
set_option autoImplicit false

open Lean AUXLib AUXLib.BinaryTree AUXLib.BinaryTree.Paths

namespace BinaryTreePredecessorValueFactsTests
universe u v
variable {Key : Type u} {Value : Type v} [DecidableEq Key] [LT Key] [DecidableLT Key]
local instance : DecidableSetoid Key := DecidableSetoid.ofEq Key
open Tree (make_tree)

def signature_tree_kv_make_tree_equiv (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) :
    tree_kv (make_tree l k v r) q w ↔
      tree_kv (make_tree l (k, v).1 (k, v).2 r) q w :=
  PredecessorFacts.tree_kv_make_tree_equiv l k v r q w

def signature_tree_kv_key_l (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv l q w) : q < k :=
  PredecessorFacts.tree_kv_key_l l k v r q w hs h

def signature_tree_kv_key_r (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv r q w) : k < q :=
  PredecessorFacts.tree_kv_key_r l k v r q w hs h

def signature_tree_kv_combine_tree_iff (k₀ : Key) (v₀ : Value) (tr₀ tr : Tree Key Value)
    (pt : partial_tree Key Value) (k : Key) (v : Value) :
    tree_kv (combine_tree (pt ++ [RH k₀ v₀ tr₀]) tr) k v ↔
      tree_kv (combine_tree pt tr) k v ∨ tree_kv tr₀ k v ∨ (k = k₀ ∧ v = v₀) :=
  PredecessorFacts.tree_kv_combine_tree_iff k₀ v₀ tr₀ tr pt k v

def signature_tree_kv_key_combine_lt (l₁ : Tree Key Value) (k₁ : Key) (v₁ : Value)
    (r₁ : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value)
    (hs : SearchTree (make_tree (make_tree l₁ k₁ v₁ r₁) k v r))
    (h : tree_kv (combine_tree (find_pre l₁ k₁ v₁ r₁).pt
      (find_pre l₁ k₁ v₁ r₁).l_tree) q w) : q < k :=
  PredecessorFacts.tree_kv_key_combine_lt l₁ k₁ v₁ r₁ k v r q w hs h

def signature_tree_kv_key_combine_gt (l : Tree Key Value) (k₁ : Key) (v₁ : Value)
    (l₂ : Tree Key Value) (k : Key) (v : Value) (r₂ : Tree Key Value)
    (q : Key) (w : Value)
    (hs : SearchTree (make_tree l k₁ v₁ (make_tree l₂ k v r₂)))
    (h : tree_kv (combine_tree (find_pre l₂ k v r₂).pt
      (find_pre l₂ k v r₂).l_tree) q w) : k₁ < q :=
  PredecessorFacts.tree_kv_key_combine_gt l k₁ v₁ l₂ k v r₂ q w hs h

def signature_tree_kv_pre (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (_hs : SearchTree (make_tree l k v r)) :
    tree_kv (make_tree l k v r) (find_pre l k v r).k (find_pre l k v r).v :=
  PredecessorFacts.tree_kv_pre l k v r _hs

def signature_tree_kv_lt_pre (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (_hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) (hlt : q < (find_pre l k v r).k) :
    tree_kv (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q w :=
  PredecessorFacts.tree_kv_lt_pre hirr l k v r q w _hs h hlt

def signature_tree_kv_combine_make (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value)
    (_hs : SearchTree (make_tree l k v r))
    (h : tree_kv (combine_tree (find_pre l k v r).pt (find_pre l k v r).l_tree) q w) :
    tree_kv (make_tree l k v r) q w :=
  PredecessorFacts.tree_kv_combine_make l k v r q w _hs h

def signature_tree_kv_pre_max
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) : ¬ (find_pre l k v r).k < q :=
  PredecessorFacts.tree_kv_pre_max htrans hirr l k v r q w hs h

def signature_tree_kv_unique_in_pre
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (l : Tree Key Value) (k : Key) (v : Value) (r : Tree Key Value)
    (q : Key) (w : Value) (hs : SearchTree (make_tree l k v r))
    (h : tree_kv (make_tree l k v r) q w) (heq : q = (find_pre l k v r).k) :
    w = (find_pre l k v r).v :=
  PredecessorFacts.tree_kv_unique_in_pre htrans hirr l k v r q w hs h heq

def signature_tree_kv_key_l_del
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x) (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) (target : Key)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv (tree_delete' target l) q w) : q < k :=
  PredecessorFacts.tree_kv_key_l_del htrans hirr htotal l k v r q w target hs h

def signature_tree_kv_key_r_del
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x) (l : Tree Key Value) (k : Key) (v : Value)
    (r : Tree Key Value) (q : Key) (w : Value) (target : Key)
    (hs : SearchTree (make_tree l k v r)) (h : tree_kv (tree_delete' target r) q w) : k < q :=
  PredecessorFacts.tree_kv_key_r_del htrans hirr htotal l k v r q w target hs h

def signature_tree_kv_delete_neq
    (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
    (hirr : ∀ x : Key, ¬ x < x)
    (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x) (tr : Tree Key Value) (k : Key) (v : Value) (target : Key)
    (hs : SearchTree tr) (h : tree_kv (tree_delete' target tr) k v) : target ≠ k :=
  PredecessorFacts.tree_kv_delete_neq htrans hirr htotal tr k v target hs h

end BinaryTreePredecessorValueFactsTests

run_cmd do
  let env ← getEnv
  let names := #[`tree_kv_make_tree_equiv,
    `tree_kv_key_l,
    `tree_kv_key_r,
    `tree_kv_combine_tree_iff,
    `tree_kv_key_combine_lt,
    `tree_kv_key_combine_gt,
    `tree_kv_pre,
    `tree_kv_lt_pre,
    `tree_kv_combine_make,
    `tree_kv_pre_max,
    `tree_kv_unique_in_pre,
    `tree_kv_key_l_del,
    `tree_kv_key_r_del,
    `tree_kv_delete_neq]
  unless names.size = 14 && names.toList.eraseDups.length = 14 do
    throwError "value helper manifest must contain fourteen distinct names"
  for suffix in names do
    match env.find? (`AUXLib.BinaryTree.Paths.PredecessorFacts ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing value helper: {suffix}"
    let signature := `BinaryTreePredecessorValueFactsTests ++ Name.mkSimple ("signature_" ++ suffix.toString)
    match env.find? signature with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing full value helper signature: {signature}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    let isSource := (`AUXLib.BinaryTree.Paths.PredecessorFacts).isPrefixOf n
    let isTest := (`BinaryTreePredecessorValueFactsTests).isPrefixOf n
    if isSource || isTest then
      if isSource then sourceCount := sourceCount + 1
      if isTest then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "value helper source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 23 && testCount ≥ 14 do
    throwError "incomplete value helper declaration audit"
  logInfo m!"Predecessor value helpers: fourteen full generic signatures; {sourceCount} source/private and {testCount} test declarations audited"
