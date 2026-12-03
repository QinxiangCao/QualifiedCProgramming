import AUXLib.BinaryTree.Map
import AUXLib.BinaryTree.SearchTree

/- Corresponds to the semantic declarations of auxlibs/BinaryTree.v:1004-1370.
The ten Ltac declarations at 1149-1277 are in BinaryTree/Automation.lean. -/
namespace AUXLib.BinaryTree.Abstraction

open KEY_NOTAIION_SIG
universe u v w k a
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max u w} Node)
  (Key : KEY_SIG.{u, k} Node) (Value : VALUE_SIG.{u, a} Node)

def tree_kv (tr : BinTree.t) (k : Key.t) (v : Value.t) : Prop :=
  ∃ n, BinaryTreeBasic.In BinTree n tr ∧ Key.eq k (Key.of_node n) ∧ v = Value.of_node n

theorem tree_kv_empty (k : Key.t) (v : Value.t) : ¬tree_kv BinTree Key Value BinTree.empty k v := by
  rintro ⟨n, hn, _⟩
  exact BinaryTreeBasic.not_in_empty BinTree n hn

theorem tree_kv_empty_iff (k : Key.t) (v : Value.t) :
    tree_kv BinTree Key Value BinTree.empty k v ↔ False :=
  ⟨tree_kv_empty BinTree Key Value k v, False.elim⟩

theorem tree_kv_make_tree_iff (n : Node.t) (l r : BinTree.t) (k : Key.t) (v : Value.t) :
    tree_kv BinTree Key Value (BinTree.make_tree n l r) k v ↔
      tree_kv BinTree Key Value l k v ∨ (Key.eq k (Key.of_node n) ∧ v = Value.of_node n) ∨
      tree_kv BinTree Key Value r k v := by
  simp only [tree_kv, BinaryTreeBasic.in_make_tree_iff]
  constructor
  · rintro ⟨n0, (hn | hl | hr), hk, hv⟩
    · subst n0; exact Or.inr (Or.inl ⟨hk, hv⟩)
    · exact Or.inl ⟨n0, hl, hk, hv⟩
    · exact Or.inr (Or.inr ⟨n0, hr, hk, hv⟩)
  · rintro (⟨n0, hl, hk, hv⟩ | ⟨hk, hv⟩ | ⟨n0, hr, hk, hv⟩)
    · exact ⟨n0, Or.inr (Or.inl hl), hk, hv⟩
    · exact ⟨n, Or.inl rfl, hk, hv⟩
    · exact ⟨n0, Or.inr (Or.inr hr), hk, hv⟩

-- Source is a Definition proved with Qed: retain opaque proof status.
theorem tree_kv_key_set (tr : BinTree.t) (k : Key.t) (v : Value.t)
    (h : tree_kv BinTree Key Value tr k v) : SearchTree.key_set BinTree Key tr k := by
  rcases h with ⟨n, hn, hk, _⟩
  exact (SearchTree.Lean.key_set_iff_elements BinTree Key tr k).mpr ⟨n, hn, hk⟩

def Abs (tr : BinTree.t) (m : Key.t → Option Value.t) : Prop :=
  ∀ k v, m k = some v ↔ tree_kv BinTree Key Value tr k v

theorem Abs_domain (tr : BinTree.t) (m : Key.t → Option Value.t)
    (h : Abs BinTree Key Value tr m) :
    SetEquiv Key (SearchTree.key_set BinTree Key tr) (MAP_SIG.domain Key Value m) := by
  intro k
  constructor
  · intro hk
    rcases (SearchTree.Lean.key_set_iff_elements BinTree Key tr k).mp hk with ⟨n, hn, he⟩
    have hm := (h k (Value.of_node n)).mpr ⟨n, hn, he, rfl⟩
    simp only [MAP_SIG.domain, hm]
  · intro hm
    cases he : m k with
    | none => simp [MAP_SIG.domain, he] at hm
    | some v => exact tree_kv_key_set BinTree Key Value tr k v ((h k v).mp he)

theorem Abs_empty : Abs BinTree Key Value BinTree.empty (MAP_SIG.empty Key Value) :=
  fun k v => (MapFacts.empty_iff Key Value k v).trans (tree_kv_empty_iff BinTree Key Value k v).symm

theorem Abs_empty_inv (m : Key.t → Option Value.t) (h : Abs BinTree Key Value BinTree.empty m) :
    MAP_SIG.equiv Key Value m (MAP_SIG.empty Key Value) := by
  intro k
  cases he : m k with
  | none => rfl
  | some v => exact (tree_kv_empty BinTree Key Value k v ((h k v).mp he)).elim

theorem Abs_make_tree (n : Node.t) (l r : BinTree.t) (ml mr : Key.t → Option Value.t)
    (hs : SearchTree.SearchTree BinTree Key (BinTree.make_tree n l r))
    (hl : Abs BinTree Key Value l ml) (hr : Abs BinTree Key Value r mr) :
    Abs BinTree Key Value (BinTree.make_tree n l r)
      (MAP_SIG.merge Key Value (MAP_SIG.merge Key Value ml (MAP_SIG.singleton Key Value (Key.of_node n) (Value.of_node n))) mr) := by
  rcases (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs with ⟨hleft, hright, _, _⟩
  have hls : keys_keys_lt Key (MAP_SIG.domain Key Value ml)
      (MAP_SIG.domain Key Value (MAP_SIG.singleton Key Value (Key.of_node n) (Value.of_node n))) := by
    intro x y hx hy
    have hx' := (Abs_domain BinTree Key Value l ml hl x).mpr hx
    have hy' := (MapFacts.singleton_domain Key Value (Key.of_node n) (Value.of_node n) y).mp hy
    exact (Key.lt_compat.proper x x (Key.eq_equiv.refl x) y (Key.of_node n) hy').mpr (hleft x hx')
  have hmr : keys_keys_lt Key
      (MAP_SIG.domain Key Value (MAP_SIG.merge Key Value ml (MAP_SIG.singleton Key Value (Key.of_node n) (Value.of_node n))))
      (MAP_SIG.domain Key Value mr) := by
    intro x y hx hy
    have hy' := (Abs_domain BinTree Key Value r mr hr y).mpr hy
    rcases (MapFacts.merge_domain Key Value ml _ hls x).mp hx with hx | hx
    · exact Key.lt_strorder.trans x (Key.of_node n) y
        (hleft x ((Abs_domain BinTree Key Value l ml hl x).mpr hx)) (hright y hy')
    · have hx' := (MapFacts.singleton_domain Key Value (Key.of_node n) (Value.of_node n) x).mp hx
      exact (Key.lt_compat.proper x (Key.of_node n) hx' y y (Key.eq_equiv.refl y)).mpr (hright y hy')
  intro k v
  rw [MapFacts.merge_iff Key Value _ _ k v hmr, MapFacts.merge_iff Key Value _ _ k v hls,
    hl k v, hr k v, MapFacts.single_iff, tree_kv_make_tree_iff]
  exact or_assoc

theorem Abs_make_tree_revert (n : Node.t) (l r : BinTree.t) (m : Key.t → Option Value.t)
    (hs : SearchTree.SearchTree BinTree Key (BinTree.make_tree n l r))
    (h : Abs BinTree Key Value (BinTree.make_tree n l r) m) :
    Abs BinTree Key Value l (MAP_SIG.filter_lt Key Value (Key.of_node n) m) ∧
      Abs BinTree Key Value r (MAP_SIG.filter_gt Key Value (Key.of_node n) m) ∧
      m (Key.of_node n) = some (Value.of_node n) := by
  rcases (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs with ⟨hleft, hright, _, _⟩
  have hm (k : Key.t) (v : Value.t) := (h k v).trans (tree_kv_make_tree_iff BinTree Key Value n l r k v)
  refine ⟨?_, ?_, (hm _ _).mpr (Or.inr (Or.inl ⟨Key.eq_equiv.refl _, rfl⟩))⟩
  · intro k v
    rw [MapFacts.filter_lt_iff]
    constructor
    · rintro ⟨hk, hlt⟩
      rcases (hm k v).mp hk with hl | ⟨he, _⟩ | hr
      · exact hl
      · exfalso; key_order Key
      · have hgt := hright k (tree_kv_key_set BinTree Key Value r k v hr)
        exfalso; key_order Key
    · intro hl
      exact ⟨(hm k v).mpr (Or.inl hl), hleft k (tree_kv_key_set BinTree Key Value l k v hl)⟩
  · intro k v
    rw [MapFacts.filter_gt_iff]
    constructor
    · rintro ⟨hk, hgt⟩
      rcases (hm k v).mp hk with hl | ⟨he, _⟩ | hr
      · have hlt := hleft k (tree_kv_key_set BinTree Key Value l k v hl)
        exfalso; key_order Key
      · exfalso; key_order Key
      · exact hr
    · intro hr
      exact ⟨(hm k v).mpr (Or.inr (Or.inr hr)), hright k (tree_kv_key_set BinTree Key Value r k v hr)⟩

end AUXLib.BinaryTree.Abstraction
