import AUXLib.BinaryTree.Key

/- Corresponds to auxlibs/BinaryTree.v:855-1002 (SearchTree). -/
namespace AUXLib.BinaryTree.SearchTree

open KEY_NOTAIION_SIG
universe u v w k
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max u w} Node)
  (Key : KEY_SIG.{u, k} Node)

def key_set (tr : BinTree.t) : Key.t → Prop :=
  keys_union Key (((BinaryTreeBasic.elements BinTree tr).map Key.of_node).map (Sets_singleton_setoid Key))

def SearchTree (tr : BinTree.t) : Prop :=
  (BinTree.t_rect (fun _ => ULift.{max u w} Prop) ⟨True⟩
    (fun n l Pl r Pr => ⟨keys_key_lt Key (key_set BinTree Key l) (Key.of_node n) ∧
      key_keys_lt Key (Key.of_node n) (key_set BinTree Key r) ∧ Pl.down ∧ Pr.down⟩) tr).down

theorem SearchTree_empty : SearchTree BinTree Key BinTree.empty := by
  unfold SearchTree
  rw [BinTree.t_rect_empty]
  trivial

theorem SearchTree_make_tree (n : Node.t) (l r : BinTree.t) :
    SearchTree BinTree Key (BinTree.make_tree n l r) ↔
      keys_key_lt Key (key_set BinTree Key l) (Key.of_node n) ∧
      key_keys_lt Key (Key.of_node n) (key_set BinTree Key r) ∧
      SearchTree BinTree Key l ∧ SearchTree BinTree Key r := by
  unfold SearchTree
  rw [BinTree.t_rect_make_tree]

theorem key_set_equiv (tr : BinTree.t) (k : Key.t) :
    key_set BinTree Key tr k ↔ (key_set BinTree Key tr) k := Iff.rfl

theorem key_set_empty : SetEquiv Key (key_set BinTree Key BinTree.empty) (KEY_NOTAIION_SIG.Empty Key) := by
  unfold key_set
  rw [BinaryTreeBasic.elements_empty]
  exact fun _ => Iff.rfl

-- Internal bridge for proofs; the public definition remains the source list fold.
theorem Lean.key_set_iff_elements (tr : BinTree.t) (k : Key.t) :
    key_set BinTree Key tr k ↔ ∃ n, BinaryTreeBasic.In BinTree n tr ∧ Key.eq k (Key.of_node n) := by
  unfold key_set
  rw [keys_union_iff]
  simp only [AUXLib.In, List.mem_map, BinaryTreeBasic.In]
  constructor
  · rintro ⟨s, ⟨x, ⟨n, hn, rfl⟩, rfl⟩, hk⟩
    exact ⟨n, hn, hk⟩
  · rintro ⟨n, hn, hk⟩
    exact ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, hk⟩

theorem key_set_make_tree (n : Node.t) (l r : BinTree.t) :
    SetEquiv Key (key_set BinTree Key (BinTree.make_tree n l r))
      (KEY_NOTAIION_SIG.Union Key
        (KEY_NOTAIION_SIG.Union Key (key_set BinTree Key l) (Sets_singleton_setoid Key (Key.of_node n)))
        (key_set BinTree Key r)) := by
  intro k
  simp only [KEY_NOTAIION_SIG.Union, Lean.key_set_iff_elements, BinaryTreeBasic.in_make_tree_iff]
  constructor
  · rintro ⟨n0, (hn | hl | hr), hk⟩
    · subst n0; exact Or.inl (Or.inr hk)
    · exact Or.inl (Or.inl ⟨n0, hl, hk⟩)
    · exact Or.inr ⟨n0, hr, hk⟩
  · rintro ((⟨n0, hl, hk⟩ | hk) | ⟨n0, hr, hk⟩)
    · exact ⟨n0, Or.inr (Or.inl hl), hk⟩
    · exact ⟨n, Or.inl rfl, hk⟩
    · exact ⟨n0, Or.inr (Or.inr hr), hk⟩

attribute [local instance] keys_keys_lt_congr

theorem key_set_list_lt_make_tree (kss1 kss2 : List (Key.t → Prop)) (n : Node.t) (l r : BinTree.t)
    (h : SearchTree BinTree Key (BinTree.make_tree n l r))
    (h' : keys_list_lt Key (kss1 ++ key_set BinTree Key (BinTree.make_tree n l r) :: kss2)) :
    keys_list_lt Key (kss1 ++ key_set BinTree Key l :: Sets_singleton_setoid Key (Key.of_node n) ::
      key_set BinTree Key r :: kss2) := by
  apply keys_list_lt_replace_sublist Key kss1 [key_set BinTree Key (BinTree.make_tree n l r)]
    [key_set BinTree Key l, Sets_singleton_setoid Key (Key.of_node n), key_set BinTree Key r] kss2 ?_ h'
  intro _
  rcases (SearchTree_make_tree BinTree Key n l r).mp h with ⟨hl, hr, _, _⟩
  constructor
  · simp only [keys_list_lt, keys_union, keys_keys_lt_union, keys_keys_lt_empty_set, and_true]
    exact ⟨⟨(keys_key_lt_iff Key _ _).mp hl, keys_key_keys_lt_trans Key _ _ _ hl hr⟩,
      (key_keys_lt_iff Key _ _).mp hr⟩
  · intro k
    simpa only [keys_union, KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Empty, or_false, or_assoc]
      using key_set_make_tree BinTree Key n l r k

end AUXLib.BinaryTree.SearchTree

open Lean Elab Command in
elab "binary_tree_search_notation " tree:term:max key:term:max : command => do
  elabCommand (← `(local postfix:max ".(keys)" => AUXLib.BinaryTree.SearchTree.key_set $tree $key))
