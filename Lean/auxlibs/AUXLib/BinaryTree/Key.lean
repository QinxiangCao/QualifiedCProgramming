import AUXLib.BinaryTree.Interface
import AUXLib.OrdersDecFact.Generic

/-! BinaryTree.v: KEY_SIG, KEY_NOTAIION_SIG, VALUE_NOTAIION_SIG.
These abstract interfaces do not depend on the concrete BST example model. -/

namespace AUXLib.BinaryTree

universe u v

structure KEY_SIG (Node : NODE_SIG.{u}) where
  t : Type v
  eq : t → t → Prop
  eq_equiv : AUXLib.Equivalence eq
  lt : t → t → Prop
  lt_strorder : CoqOrders.StrictOrder lt
  lt_compat : Proper (eq ==> eq ==> Iff) lt
  compare : t → t → CoqOrders.comparison
  compare_spec : ∀ x y, CoqOrders.CompareSpec (eq x y) (lt x y) (lt y x) (compare x y)
  eq_dec : ∀ x y, Decidable (eq x y)
  le : t → t → Prop
  le_lteq : ∀ x y, le x y ↔ lt x y ∨ eq x y
  lt_total : ∀ x y, lt x y ∨ eq x y ∨ lt y x
  of_node : Node.t → t

namespace KEY_SIG
variable {Node : NODE_SIG.{u}} (Key : KEY_SIG.{u, v} Node)

attribute [instance] eq_equiv lt_strorder lt_compat

abbrev toOrderedTypeFull : CoqOrders.OrderedTypeFull.{v} where
  t := Key.t
  eq := Key.eq
  eq_equiv := Key.eq_equiv
  lt := Key.lt
  lt_strorder := Key.lt_strorder
  lt_compat := Key.lt_compat
  compare := Key.compare
  compare_spec := Key.compare_spec
  eq_dec := Key.eq_dec
  le := Key.le
  le_lteq := Key.le_lteq

def ofOrder (Node : NODE_SIG.{u}) (O : CoqOrders.OrderedTypeFull.{v}) (of_node : Node.t → O.t) : KEY_SIG Node where
  t := O.t
  eq := O.eq
  eq_equiv := O.eq_equiv
  lt := O.lt
  lt_strorder := O.lt_strorder
  lt_compat := O.lt_compat
  compare := O.compare
  compare_spec := O.compare_spec
  eq_dec := O.eq_dec
  le := O.le
  le_lteq := O.le_lteq
  lt_total := CoqOrders.OrderedTypeFullFacts.lt_total O
  of_node := of_node

abbrev compare_eq_iff := CoqOrders.OrderedTypeFullFacts.compare_eq_iff Key.toOrderedTypeFull
abbrev compare_eq {x y : Key.t} : Key.compare x y = .eq → Key.eq x y :=
  CoqOrders.OrderedTypeFullFacts.compare_eq Key.toOrderedTypeFull
abbrev compare_lt_iff := CoqOrders.OrderedTypeFullFacts.compare_lt_iff Key.toOrderedTypeFull
abbrev compare_gt_iff := CoqOrders.OrderedTypeFullFacts.compare_gt_iff Key.toOrderedTypeFull
abbrev compare_nlt_iff := CoqOrders.OrderedTypeFullFacts.compare_nlt_iff Key.toOrderedTypeFull
abbrev compare_ngt_iff := CoqOrders.OrderedTypeFullFacts.compare_ngt_iff Key.toOrderedTypeFull
abbrev compare_refl := CoqOrders.OrderedTypeFullFacts.compare_refl Key.toOrderedTypeFull
abbrev compare_antisym := CoqOrders.OrderedTypeFullFacts.compare_antisym Key.toOrderedTypeFull
abbrev le_not_gt_iff := CoqOrders.OrderedTypeFullFacts.le_not_gt_iff Key.toOrderedTypeFull
abbrev lt_not_ge_iff := CoqOrders.OrderedTypeFullFacts.lt_not_ge_iff Key.toOrderedTypeFull
abbrev le_or_gt := CoqOrders.OrderedTypeFullFacts.le_or_gt Key.toOrderedTypeFull
abbrev lt_or_ge := CoqOrders.OrderedTypeFullFacts.lt_or_ge Key.toOrderedTypeFull
abbrev eq_is_le_ge := CoqOrders.OrderedTypeFullFacts.eq_is_le_ge Key.toOrderedTypeFull
abbrev compare_le_iff := CoqOrders.OrderedTypeFullFacts.compare_le_iff Key.toOrderedTypeFull
abbrev compare_ge_iff := CoqOrders.OrderedTypeFullFacts.compare_ge_iff Key.toOrderedTypeFull

instance compare_compat : Proper (Key.eq ==> Key.eq ==> _root_.Eq) Key.compare :=
  CoqOrders.OrderedTypeFullFacts.compare_compat Key.toOrderedTypeFull
instance le_compat : Proper (Key.eq ==> Key.eq ==> Iff) Key.le :=
  CoqOrders.OrderedTypeFullFacts.le_compat Key.toOrderedTypeFull
instance le_preorder : CoqOrders.PreOrder Key.le :=
  CoqOrders.OrderedTypeFullFacts.le_preorder Key.toOrderedTypeFull
instance le_order : CoqOrders.PartialOrder Key.eq Key.le :=
  CoqOrders.OrderedTypeFullFacts.le_order Key.toOrderedTypeFull
instance le_antisym : CoqOrders.Antisymmetric Key.t Key.eq Key.le :=
  CoqOrders.OrderedTypeFullFacts.le_antisym Key.toOrderedTypeFull

abbrev dec := CoqOrders.OrderedTypeFullDecFacts.dec Key.toOrderedTypeFull
abbrev lt_dec := CoqOrders.OrderedTypeFullDecFacts.lt_dec Key.toOrderedTypeFull
abbrev le_dec := CoqOrders.OrderedTypeFullDecFacts.le_dec Key.toOrderedTypeFull
abbrev gt_dec := CoqOrders.OrderedTypeFullDecFacts.gt_dec Key.toOrderedTypeFull
abbrev ge_dec := CoqOrders.OrderedTypeFullDecFacts.ge_dec Key.toOrderedTypeFull
abbrev lt_ge_dec := CoqOrders.OrderedTypeFullDecFacts.lt_ge_dec Key.toOrderedTypeFull
abbrev lt_le_dec := CoqOrders.OrderedTypeFullDecFacts.lt_le_dec Key.toOrderedTypeFull
abbrev le_gt_dec := CoqOrders.OrderedTypeFullDecFacts.le_gt_dec Key.toOrderedTypeFull
abbrev gt_le_dec := CoqOrders.OrderedTypeFullDecFacts.gt_le_dec Key.toOrderedTypeFull
abbrev ge_lt_dec := CoqOrders.OrderedTypeFullDecFacts.ge_lt_dec Key.toOrderedTypeFull
end KEY_SIG

namespace KEY_NOTAIION_SIG

variable {Node : NODE_SIG.{u}} (Key : KEY_SIG.{u, v} Node)

def Sets_singleton_setoid (k : Key.t) : Key.t → Prop := fun k0 => Key.eq k0 k
def key_keys_lt (k1 : Key.t) (ks2 : Key.t → Prop) : Prop := ∀ k2, ks2 k2 → Key.lt k1 k2
def keys_key_lt (ks1 : Key.t → Prop) (k2 : Key.t) : Prop := ∀ k1, ks1 k1 → Key.lt k1 k2
def keys_keys_lt (ks1 ks2 : Key.t → Prop) : Prop := ∀ k1 k2, ks1 k1 → ks2 k2 → Key.lt k1 k2

-- Predicate-set operations here are definitionally the standard SetsClass instances.
abbrev SetEquiv := pointwise_relation Key.t Iff
abbrev Empty : Key.t → Prop := fun _ => False
abbrev Union (s t : Key.t → Prop) : Key.t → Prop := fun k => s k ∨ t k
abbrev Intersect (s t : Key.t → Prop) : Key.t → Prop := fun k => s k ∧ t k

def Sets_singleton_setoid_congr :
    Proper (Key.eq ==> SetEquiv Key) (Sets_singleton_setoid Key) where
  proper _ _ h _ := ⟨fun hk => Key.eq_equiv.trans _ _ _ hk h,
    fun hk => Key.eq_equiv.trans _ _ _ hk (Key.eq_equiv.symm _ _ h)⟩

def keys_keys_lt_congr :
    Proper (SetEquiv Key ==> SetEquiv Key ==> Iff) (keys_keys_lt Key) where
  proper _ _ hs _ _ ht := ⟨fun h x y hx hy => h x y ((hs x).mpr hx) ((ht y).mpr hy),
    fun h x y hx hy => h x y ((hs x).mp hx) ((ht y).mp hy)⟩

def key_keys_lt_congr :
    Proper (Key.eq ==> SetEquiv Key ==> Iff) (key_keys_lt Key) where
  proper _ _ hx _ _ ht :=
    ⟨fun h y hy => (Key.lt_compat.proper _ _ hx _ _ (Key.eq_equiv.refl y)).mp (h y ((ht y).mpr hy)),
      fun h y hy => (Key.lt_compat.proper _ _ hx _ _ (Key.eq_equiv.refl y)).mpr (h y ((ht y).mp hy))⟩

def keys_key_lt_congr :
    Proper (SetEquiv Key ==> Key.eq ==> Iff) (keys_key_lt Key) where
  proper _ _ ht _ _ hx :=
    ⟨fun h y hy => (Key.lt_compat.proper _ _ (Key.eq_equiv.refl y) _ _ hx).mp (h y ((ht y).mpr hy)),
      fun h y hy => (Key.lt_compat.proper _ _ (Key.eq_equiv.refl y) _ _ hx).mpr (h y ((ht y).mp hy))⟩

attribute [local instance] Sets_singleton_setoid_congr keys_keys_lt_congr
  key_keys_lt_congr keys_key_lt_congr

theorem empty_set_keys_keys_lt (ks : Key.t → Prop) : keys_keys_lt Key (Empty Key) ks :=
  fun _ _ h => h.elim
theorem keys_keys_lt_empty_set (ks : Key.t → Prop) : keys_keys_lt Key ks (Empty Key) :=
  fun _ _ _ h => h.elim

theorem keys_keys_lt_union (ks1 ks2 ks3 : Key.t → Prop) :
    keys_keys_lt Key ks1 (Union Key ks2 ks3) ↔
      keys_keys_lt Key ks1 ks2 ∧ keys_keys_lt Key ks1 ks3 := by
  constructor
  · intro h
    exact ⟨fun x y hx hy => h x y hx (Or.inl hy), fun x y hx hy => h x y hx (Or.inr hy)⟩
  · rintro ⟨h, h'⟩ x y hx (hy | hy)
    · exact h x y hx hy
    · exact h' x y hx hy

theorem union_keys_keys_lt (ks1 ks2 ks3 : Key.t → Prop) :
    keys_keys_lt Key (Union Key ks1 ks2) ks3 ↔
      keys_keys_lt Key ks1 ks3 ∧ keys_keys_lt Key ks2 ks3 := by
  constructor
  · intro h
    exact ⟨fun x y hx hy => h x y (Or.inl hx) hy, fun x y hx hy => h x y (Or.inr hx) hy⟩
  · rintro ⟨h, h'⟩ x y (hx | hx) hy
    · exact h x y hx hy
    · exact h' x y hx hy

theorem keys_keys_lt_intersect (ks1 ks2 ks3 : Key.t → Prop)
    (h : keys_keys_lt Key ks1 ks2 ∨ keys_keys_lt Key ks1 ks3) :
    keys_keys_lt Key ks1 (Intersect Key ks2 ks3) := by
  rcases h with h | h
  · exact fun x y hx hy => h x y hx hy.1
  · exact fun x y hx hy => h x y hx hy.2

theorem intersect_keys_keys_lt_l (ks1 ks2 ks3 : Key.t → Prop)
    (h : keys_keys_lt Key ks1 ks3) : keys_keys_lt Key (Intersect Key ks1 ks2) ks3 :=
  fun x y hx hy => h x y hx.1 hy

theorem intersect_keys_keys_lt_r (ks1 ks2 ks3 : Key.t → Prop)
    (h : keys_keys_lt Key ks2 ks3) : keys_keys_lt Key (Intersect Key ks1 ks2) ks3 :=
  fun x y hx hy => h x y hx.2 hy

def keys_union : List (Key.t → Prop) → Key.t → Prop
  | [] => Empty Key
  | ks :: rest => Union Key ks (keys_union rest)

theorem keys_union_iff (kss : List (Key.t → Prop)) (k : Key.t) :
    keys_union Key kss k ↔ ∃ ks, AUXLib.In ks kss ∧ ks k := by
  induction kss with
  | nil => simp [keys_union, Empty, AUXLib.In]
  | cons ks rest ih =>
    simp only [keys_union, Union, ih, AUXLib.In, List.mem_cons]
    constructor
    · rintro (h | ⟨s, hs, hk⟩)
      · exact ⟨ks, Or.inl rfl, h⟩
      · exact ⟨s, Or.inr hs, hk⟩
    · rintro ⟨s, (hs | hs), hk⟩
      · subst s; exact Or.inl hk
      · exact Or.inr ⟨s, hs, hk⟩

def keys_list_lt : List (Key.t → Prop) → Prop
  | [] => True
  | ks :: rest => keys_keys_lt Key ks (keys_union Key rest) ∧ keys_list_lt rest

theorem key_key_lt_iff (k1 k2 : Key.t) :
    Key.lt k1 k2 ↔ keys_keys_lt Key (Sets_singleton_setoid Key k1) (Sets_singleton_setoid Key k2) :=
  ⟨fun h _ _ hx hy => (Key.lt_compat.proper _ _ hx _ _ hy).mpr h,
    fun h => h k1 k2 (Key.eq_equiv.refl k1) (Key.eq_equiv.refl k2)⟩

theorem keys_key_lt_iff (ks : Key.t → Prop) (k : Key.t) :
    keys_key_lt Key ks k ↔ keys_keys_lt Key ks (Sets_singleton_setoid Key k) :=
  ⟨fun h x _ hx hy => (Key.lt_compat.proper _ _ (Key.eq_equiv.refl x) _ _ hy).mpr (h x hx),
    fun h x hx => h x k hx (Key.eq_equiv.refl k)⟩

theorem key_keys_lt_iff (k : Key.t) (ks : Key.t → Prop) :
    key_keys_lt Key k ks ↔ keys_keys_lt Key (Sets_singleton_setoid Key k) ks :=
  ⟨fun h _ y hx hy => (Key.lt_compat.proper _ _ hx _ _ (Key.eq_equiv.refl y)).mpr (h y hy),
    fun h y hy => h k y (Key.eq_equiv.refl k) hy⟩

theorem keys_key_keys_lt_trans (ks1 : Key.t → Prop) (ks2 : Key.t) (ks3 : Key.t → Prop)
    (h : keys_key_lt Key ks1 ks2) (h' : key_keys_lt Key ks2 ks3) : keys_keys_lt Key ks1 ks3 :=
  fun x y hx hy => Key.lt_strorder.trans x ks2 y (h x hx) (h' y hy)

theorem key_key_keys_lt_trans (ks1 ks2 : Key.t) (ks3 : Key.t → Prop)
    (h : Key.lt ks1 ks2) (h' : key_keys_lt Key ks2 ks3) : key_keys_lt Key ks1 ks3 :=
  fun y hy => Key.lt_strorder.trans ks1 ks2 y h (h' y hy)

theorem keys_union_app (kss1 kss2 : List (Key.t → Prop)) :
    SetEquiv Key (keys_union Key (kss1 ++ kss2)) (Union Key (keys_union Key kss1) (keys_union Key kss2)) := by
  intro k
  induction kss1 with
  | nil => simp [keys_union, Union, Empty]
  | cons ks rest ih => simpa only [List.cons_append, keys_union, Union, or_assoc] using or_congr Iff.rfl ih

theorem keys_list_lt_app_iff (kss1 kss2 : List (Key.t → Prop)) :
    keys_list_lt Key (kss1 ++ kss2) ↔ keys_list_lt Key kss1 ∧ keys_list_lt Key kss2 ∧
      keys_keys_lt Key (keys_union Key kss1) (keys_union Key kss2) := by
  induction kss1 with
  | nil => simp [keys_list_lt, keys_union, empty_set_keys_keys_lt]
  | cons ks rest ih =>
    simp only [List.cons_append, keys_list_lt, keys_union, ih]
    have he := (keys_keys_lt_congr Key).proper ks ks (fun _ => Iff.rfl)
      _ _ (keys_union_app Key rest kss2)
    rw [he, keys_keys_lt_union, union_keys_keys_lt]
    constructor
    · rintro ⟨⟨a, b⟩, c, d, e⟩
      exact ⟨⟨a, c⟩, d, b, e⟩
    · rintro ⟨⟨a, c⟩, d, b, e⟩
      exact ⟨⟨a, b⟩, c, d, e⟩

theorem keys_sublist_lt (kss1 kss2 kss3 : List (Key.t → Prop))
    (h : keys_list_lt Key (kss1 ++ (kss2 ++ kss3))) : keys_list_lt Key kss2 := by
  exact ((keys_list_lt_app_iff Key kss2 kss3).mp ((keys_list_lt_app_iff Key kss1 (kss2 ++ kss3)).mp h).2.1).1

theorem keys_list_lt_replace_sublist (kss1 kss2 kss2' kss3 : List (Key.t → Prop))
    (h : keys_list_lt Key kss2 → keys_list_lt Key kss2' ∧ SetEquiv Key (keys_union Key kss2) (keys_union Key kss2'))
    (h' : keys_list_lt Key (kss1 ++ (kss2 ++ kss3))) : keys_list_lt Key (kss1 ++ (kss2' ++ kss3)) := by
  rcases (keys_list_lt_app_iff Key (kss1 ++ kss2) kss3).mp
    (by simpa only [List.append_assoc] using h') with ⟨h12, h3, h123⟩
  rcases (keys_list_lt_app_iff Key kss1 kss2).mp h12 with ⟨h1, h2, h12⟩
  rcases h h2 with ⟨h2', he⟩
  rw [← List.append_assoc]
  apply (keys_list_lt_app_iff Key (kss1 ++ kss2') kss3).mpr
  refine ⟨(keys_list_lt_app_iff Key kss1 kss2').mpr ⟨h1, h2', ?_⟩, h3, ?_⟩
  · exact ((keys_keys_lt_congr Key).proper _ _ (fun _ => Iff.rfl) _ _ he).mp h12
  · have he' : SetEquiv Key (keys_union Key (kss1 ++ kss2)) (keys_union Key (kss1 ++ kss2')) :=
      fun k => (keys_union_app Key kss1 kss2 k).trans
        ((or_congr Iff.rfl (he k)).trans (keys_union_app Key kss1 kss2' k).symm)
    exact ((keys_keys_lt_congr Key).proper _ _ he' _ _ (fun _ => Iff.rfl)).mp h123

theorem keys_list_lt_replace_1 (kss1 : List (Key.t → Prop)) (ks2 ks2' : Key.t → Prop)
    (kss3 : List (Key.t → Prop)) (h : SetEquiv Key ks2 ks2')
    (h' : keys_list_lt Key (kss1 ++ ks2 :: kss3)) : keys_list_lt Key (kss1 ++ ks2' :: kss3) := by
  have hreplace : keys_list_lt Key [ks2] → keys_list_lt Key [ks2'] ∧
      SetEquiv Key (keys_union Key [ks2]) (keys_union Key [ks2']) := by
    intro _
    exact ⟨⟨keys_keys_lt_empty_set Key ks2', True.intro⟩, fun k => or_congr (h k) Iff.rfl⟩
  simpa only [List.append_assoc, List.singleton_append] using
    keys_list_lt_replace_sublist Key kss1 [ks2] [ks2'] kss3 hreplace
      (by simpa only [List.append_assoc, List.singleton_append] using h')

theorem keys_list_lt_len_2 (ks1 ks2 : Key.t → Prop) :
    keys_list_lt Key [ks1, ks2] ↔ keys_keys_lt Key ks1 ks2 := by
  simp only [keys_list_lt, keys_union, keys_keys_lt_union, keys_keys_lt_empty_set, and_true]

end KEY_NOTAIION_SIG
end AUXLib.BinaryTree

macro "key_order " key:term : tactic =>
  `(tactic| ordered_type_order ($key).toOrderedTypeFull)
macro "key_iorder " key:term : tactic =>
  `(tactic| ordered_type_iorder ($key).toOrderedTypeFull)

open Lean Elab Command in
elab "binary_tree_key_notation " key:term : command => do
  elabCommand (← `(local infix:50 " == " => AUXLib.CoqOrders.OrderedTypeFull.eq (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key)))
  elabCommand (← `(local infix:50 " ~= " => fun x y => ¬AUXLib.CoqOrders.OrderedTypeFull.eq (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) x y))
  elabCommand (← `(local infix:50 " < " => AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key)))
  elabCommand (← `(local infix:50 " > " => fun x y => AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y x))
  elabCommand (← `(local infix:50 " <= " => AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key)))
  elabCommand (← `(local infix:50 " >= " => fun x y => AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y x))
  elabCommand (← `(local infix:50 " ?= " => AUXLib.CoqOrders.OrderedTypeFull.compare (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key)))
  elabCommand (← `(local postfix:max ".(key)" => AUXLib.BinaryTree.KEY_SIG.of_node $key))
  elabCommand (← `(local infix:50 " -<= " => AUXLib.BinaryTree.KEY_NOTAIION_SIG.key_keys_lt $key))
  elabCommand (← `(local infix:50 " =<- " => AUXLib.BinaryTree.KEY_NOTAIION_SIG.keys_key_lt $key))
  elabCommand (← `(local infix:50 " =<= " => AUXLib.BinaryTree.KEY_NOTAIION_SIG.keys_keys_lt $key))
  elabCommand (← `(local notation:50 x:51 " < " y:51 " < " z:51 => AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) x y ∧ AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y z))
  elabCommand (← `(local notation:50 x:51 " <= " y:51 " <= " z:51 => AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) x y ∧ AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y z))
  elabCommand (← `(local notation:50 x:51 " < " y:51 " <= " z:51 => AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) x y ∧ AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y z))
  elabCommand (← `(local notation:50 x:51 " <= " y:51 " < " z:51 => AUXLib.CoqOrders.OrderedTypeFull.le (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) x y ∧ AUXLib.CoqOrders.OrderedTypeFull.lt (AUXLib.BinaryTree.KEY_SIG.toOrderedTypeFull $key) y z))

open Lean Elab Command in
elab "binary_tree_value_notation " value:term : command => do
  elabCommand (← `(local postfix:max ".(val)" => AUXLib.BinaryTree.VALUE_SIG.of_node $value))
