import AUXLib.BinaryTree.Key

/- Corresponds to auxlibs/BinaryTree.v:537-853 (MAP_SIG and MapFacts).
The definition-only Coq modules are namespaces with explicit Key/Value dictionaries. -/
namespace AUXLib.BinaryTree

universe u v w

namespace MAP_SIG
variable {Node : NODE_SIG.{u}} (Key : KEY_SIG.{u, v} Node) (Value : VALUE_SIG.{u, w} Node)

def equiv (m1 m2 : Key.t → Option Value.t) : Prop := ∀ k, m1 k = m2 k
def empty : Key.t → Option Value.t := fun _ => none
def singleton (k0 : Key.t) (v0 : Value.t) : Key.t → Option Value.t :=
  fun k => @ite _ (Key.eq k k0) (Key.eq_dec k k0) (some v0) none
def merge (m1 m2 : Key.t → Option Value.t) : Key.t → Option Value.t :=
  fun k => match m1 k, m2 k with
    | some v, none => some v
    | none, some v => some v
    | some v1, some v2 => @ite _ (v1 = v2) (Value.eq_dec v1 v2) (some v1) none
    | _, _ => none
def filter_lt (k0 : Key.t) (m : Key.t → Option Value.t) : Key.t → Option Value.t :=
  fun k => match Key.lt_ge_dec k k0 with
    | .left _ => m k
    | .right _ => none
def filter_gt (k0 : Key.t) (m : Key.t → Option Value.t) : Key.t → Option Value.t :=
  fun k => match Key.gt_le_dec k k0 with
    | .left _ => m k
    | .right _ => none
def insert (k0 : Key.t) (v0 : Value.t) (m : Key.t → Option Value.t) : Key.t → Option Value.t :=
  fun k => @ite _ (Key.eq k k0) (Key.eq_dec k k0) (some v0) (m k)
def delete (k0 : Key.t) (m : Key.t → Option Value.t) : Key.t → Option Value.t :=
  fun k => @ite _ (Key.eq k k0) (Key.eq_dec k k0) none (m k)
def domain (m : Key.t → Option Value.t) : Key.t → Prop :=
  fun k => match m k with | some _ => True | _ => False
end MAP_SIG

namespace MapFacts
open KEY_NOTAIION_SIG
variable {Node : NODE_SIG.{u}} (Key : KEY_SIG.{u, v} Node) (Value : VALUE_SIG.{u, w} Node)

theorem empty_iff (k : Key.t) (v : Value.t) : MAP_SIG.empty Key Value k = some v ↔ False :=
  ⟨fun h => Option.noConfusion h, False.elim⟩

theorem single_iff (k : Key.t) (v : Value.t) (k0 : Key.t) (v0 : Value.t) :
    MAP_SIG.singleton Key Value k v k0 = some v0 ↔ Key.eq k0 k ∧ v0 = v := by
  unfold MAP_SIG.singleton
  split <;> simp_all [eq_comm]

private theorem domain_some (m : Key.t → Option Value.t) (k : Key.t) (v : Value.t)
    (h : m k = some v) : MAP_SIG.domain Key Value m k := by
  simp only [MAP_SIG.domain, h]

theorem merge_iff (m1 m2 : Key.t → Option Value.t) (k : Key.t) (v : Value.t)
    (h : keys_keys_lt Key (MAP_SIG.domain Key Value m1) (MAP_SIG.domain Key Value m2)) :
    MAP_SIG.merge Key Value m1 m2 k = some v ↔ m1 k = some v ∨ m2 k = some v := by
  have disjoint (v1 v2 : Value.t) (h1 : m1 k = some v1) (h2 : m2 k = some v2) : False :=
    Key.lt_strorder.irrefl k (h k k (domain_some Key Value m1 k v1 h1) (domain_some Key Value m2 k v2 h2))
  cases h1 : m1 k <;> cases h2 : m2 k <;> simp_all [MAP_SIG.merge]

theorem filter_lt_iff (m : Key.t → Option Value.t) (k0 k : Key.t) (v : Value.t) :
    MAP_SIG.filter_lt Key Value k0 m k = some v ↔ m k = some v ∧ Key.lt k k0 := by
  unfold MAP_SIG.filter_lt
  cases Key.lt_ge_dec k k0 with
  | left h => exact ⟨fun hm => ⟨hm, h⟩, And.left⟩
  | right h =>
    have hn : ¬Key.lt k k0 := by key_order Key
    simp [hn]

theorem filter_gt_iff (m : Key.t → Option Value.t) (k0 k : Key.t) (v : Value.t) :
    MAP_SIG.filter_gt Key Value k0 m k = some v ↔ m k = some v ∧ Key.lt k0 k := by
  unfold MAP_SIG.filter_gt
  cases Key.gt_le_dec k k0 with
  | left h => exact ⟨fun hm => ⟨hm, h⟩, And.left⟩
  | right h =>
    have hn : ¬Key.lt k0 k := by key_order Key
    simp [hn]

theorem filter_lt_eq (m : Key.t → Option Value.t) (k0 k : Key.t) (h : Key.lt k k0) :
    MAP_SIG.filter_lt Key Value k0 m k = m k := by
  unfold MAP_SIG.filter_lt
  cases Key.lt_ge_dec k k0 with
  | left _ => rfl
  | right hn => exfalso; key_order Key

theorem filter_gt_eq (m : Key.t → Option Value.t) (k0 k : Key.t) (h : Key.lt k0 k) :
    MAP_SIG.filter_gt Key Value k0 m k = m k := by
  unfold MAP_SIG.filter_gt
  cases Key.gt_le_dec k k0 with
  | left _ => rfl
  | right hn => exfalso; key_order Key

theorem insert_iff (k : Key.t) (v : Value.t) (m : Key.t → Option Value.t) (k0 : Key.t) (v0 : Value.t) :
    MAP_SIG.insert Key Value k v m k0 = some v0 ↔
      (Key.eq k0 k ∧ v0 = v) ∨ (¬Key.eq k0 k ∧ m k0 = some v0) := by
  unfold MAP_SIG.insert
  split <;> simp_all [eq_comm]

theorem delete_iff (k : Key.t) (m : Key.t → Option Value.t) (k0 : Key.t) (v0 : Value.t) :
    MAP_SIG.delete Key Value k m k0 = some v0 ↔ ¬Key.eq k0 k ∧ m k0 = some v0 := by
  unfold MAP_SIG.delete
  split <;> simp_all

theorem empty_domain : SetEquiv Key (MAP_SIG.domain Key Value (MAP_SIG.empty Key Value)) (Empty Key) :=
  fun _ => Iff.rfl

theorem singleton_domain (k : Key.t) (v : Value.t) :
    SetEquiv Key (MAP_SIG.domain Key Value (MAP_SIG.singleton Key Value k v)) (Sets_singleton_setoid Key k) := by
  intro k0
  unfold MAP_SIG.domain MAP_SIG.singleton Sets_singleton_setoid
  split <;> simp_all

theorem merge_domain (m1 m2 : Key.t → Option Value.t)
    (h : keys_keys_lt Key (MAP_SIG.domain Key Value m1) (MAP_SIG.domain Key Value m2)) :
    SetEquiv Key (MAP_SIG.domain Key Value (MAP_SIG.merge Key Value m1 m2))
      (Union Key (MAP_SIG.domain Key Value m1) (MAP_SIG.domain Key Value m2)) := by
  intro k
  have hex (m : Key.t → Option Value.t) : MAP_SIG.domain Key Value m k ↔ ∃ v, m k = some v := by
    cases hm : m k <;> simp [MAP_SIG.domain, hm]
  simp only [KEY_NOTAIION_SIG.Union, hex, merge_iff Key Value m1 m2 k _ h, exists_or]

theorem insert_domain (k : Key.t) (v : Value.t) (m : Key.t → Option Value.t) :
    SetEquiv Key (MAP_SIG.domain Key Value (MAP_SIG.insert Key Value k v m))
      (Union Key (Sets_singleton_setoid Key k) (MAP_SIG.domain Key Value m)) := by
  intro k0
  by_cases h : Key.eq k0 k <;>
    simp [MAP_SIG.domain, MAP_SIG.insert, KEY_NOTAIION_SIG.Union, Sets_singleton_setoid, h]

theorem delete_domain (k : Key.t) (m : Key.t → Option Value.t) :
    SetEquiv Key (MAP_SIG.domain Key Value (MAP_SIG.delete Key Value k m))
      (Intersect Key (MAP_SIG.domain Key Value m) (fun k0 => ¬Sets_singleton_setoid Key k k0)) := by
  intro k0
  by_cases h : Key.eq k0 k <;>
    simp [MAP_SIG.domain, MAP_SIG.delete, Intersect, Sets_singleton_setoid, h]

attribute [local instance] keys_keys_lt_congr

theorem domain_list_lt_merge (ms1 : List (Key.t → Option Value.t))
    (m2 m3 : Key.t → Option Value.t) (ms4 : List (Key.t → Option Value.t))
    (h : keys_list_lt Key ((ms1 ++ m2 :: m3 :: ms4).map (MAP_SIG.domain Key Value))) :
    keys_list_lt Key ((ms1 ++ MAP_SIG.merge Key Value m2 m3 :: ms4).map (MAP_SIG.domain Key Value)) := by
  simp only [List.map_append, List.map_cons] at h ⊢
  apply keys_list_lt_replace_sublist Key (ms1.map (MAP_SIG.domain Key Value))
    [MAP_SIG.domain Key Value m2, MAP_SIG.domain Key Value m3]
    [MAP_SIG.domain Key Value (MAP_SIG.merge Key Value m2 m3)] (ms4.map (MAP_SIG.domain Key Value)) ?_ h
  intro h23
  refine ⟨⟨keys_keys_lt_empty_set Key _, trivial⟩, ?_⟩
  intro k
  have hm := merge_domain Key Value m2 m3 ((keys_list_lt_len_2 Key _ _).mp h23) k
  simpa only [keys_union, KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Empty, or_false] using hm.symm

theorem domain_list_lt_unmerge (ms1 : List (Key.t → Option Value.t))
    (m2 m3 : Key.t → Option Value.t) (ms4 : List (Key.t → Option Value.t))
    (h23 : keys_keys_lt Key (MAP_SIG.domain Key Value m2) (MAP_SIG.domain Key Value m3))
    (h : keys_list_lt Key ((ms1 ++ MAP_SIG.merge Key Value m2 m3 :: ms4).map (MAP_SIG.domain Key Value))) :
    keys_list_lt Key ((ms1 ++ m2 :: m3 :: ms4).map (MAP_SIG.domain Key Value)) := by
  simp only [List.map_append, List.map_cons] at h ⊢
  apply keys_list_lt_replace_sublist Key (ms1.map (MAP_SIG.domain Key Value))
    [MAP_SIG.domain Key Value (MAP_SIG.merge Key Value m2 m3)]
    [MAP_SIG.domain Key Value m2, MAP_SIG.domain Key Value m3] (ms4.map (MAP_SIG.domain Key Value)) ?_ h
  intro _
  refine ⟨(keys_list_lt_len_2 Key _ _).mpr h23, ?_⟩
  intro k
  simpa only [keys_union, KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Empty, or_false] using merge_domain Key Value m2 m3 h23 k

theorem domain_sublist_lt (ms1 ms2 ms3 : List (Key.t → Option Value.t))
    (h : keys_list_lt Key ((ms1 ++ (ms2 ++ ms3)).map (MAP_SIG.domain Key Value))) :
    keys_list_lt Key (ms2.map (MAP_SIG.domain Key Value)) := by
  exact keys_sublist_lt Key _ _ _ (by simpa only [List.map_append] using h)

end MapFacts
end AUXLib.BinaryTree

open Lean Elab Command in
elab "binary_tree_map_notation " key:term:max value:term:max : command => do
  elabCommand (← `(local postfix:max ".(domain)" => AUXLib.BinaryTree.MAP_SIG.domain $key $value))
  elabCommand (← `(local infixl:65 " + " => AUXLib.BinaryTree.MAP_SIG.merge $key $value))
  elabCommand (← `(local infix:50 " === " => AUXLib.BinaryTree.MAP_SIG.equiv $key $value))
