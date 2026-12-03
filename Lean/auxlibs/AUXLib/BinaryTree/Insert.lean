import AUXLib.BinaryTree.Abstraction

/- Corresponds to auxlibs/BinaryTree.v:1482-1717 (BinTreeInsert). -/
namespace AUXLib.BinaryTree.BinTreeInsert

open KEY_NOTAIION_SIG
universe u v w k a

section Insert
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max v w} Node)
  (Key : KEY_SIG.{u, k} Node)

-- The source recursor returns a tree; lift only to its independent motive level.
def insert (n0 : Node.t) : BinTree.t → BinTree.t :=
  fun tr => (BinTree.t_rect (fun _ => ULift.{w} BinTree.t)
    ⟨BinTree.make_tree n0 BinTree.empty BinTree.empty⟩
    (fun n l tr_l r tr_r =>
      match Key.dec (Key.of_node n0) (Key.of_node n) with
      | .inleft (.left _) => ⟨BinTree.make_tree n tr_l.down r⟩
      | .inright _ => ⟨BinTree.make_tree n0 l r⟩
      | .inleft (.right _) => ⟨BinTree.make_tree n l tr_r.down⟩) tr).down

theorem insert_empty (n : Node.t) :
    insert BinTree Key n BinTree.empty = BinTree.make_tree n BinTree.empty BinTree.empty := by
  unfold insert
  rw [BinTree.t_rect_empty]

theorem insert_make_tree_lt (n0 n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n0) (Key.of_node n)) :
    insert BinTree Key n0 (BinTree.make_tree n l r) =
      BinTree.make_tree n (insert BinTree Key n0 l) r := by
  unfold insert
  rw [BinTree.t_rect_make_tree]
  cases Key.dec (Key.of_node n0) (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left _ => rfl
    | right _ => exfalso; key_order Key
  | inright _ => exfalso; key_order Key

theorem insert_make_tree_eq (n0 n : Node.t) (l r : BinTree.t)
    (h : Key.eq (Key.of_node n0) (Key.of_node n)) :
    insert BinTree Key n0 (BinTree.make_tree n l r) = BinTree.make_tree n0 l r := by
  unfold insert
  rw [BinTree.t_rect_make_tree]
  cases Key.dec (Key.of_node n0) (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left _ => exfalso; key_order Key
    | right _ => exfalso; key_order Key
  | inright _ => rfl

theorem insert_make_tree_gt (n0 n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n) (Key.of_node n0)) :
    insert BinTree Key n0 (BinTree.make_tree n l r) =
      BinTree.make_tree n l (insert BinTree Key n0 r) := by
  unfold insert
  rw [BinTree.t_rect_make_tree]
  cases Key.dec (Key.of_node n0) (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left _ => exfalso; key_order Key
    | right _ => rfl
  | inright _ => exfalso; key_order Key
end Insert

section Semantics
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max u v w} Node)
  (Key : KEY_SIG.{u, k} Node)

theorem insert_key_set (n : Node.t) (tr : BinTree.t) :
    SetEquiv Key (SearchTree.key_set.{u,v,max v w,k} BinTree Key
      (insert.{u,v,max u w,k} BinTree Key n tr))
      (Union Key (Sets_singleton_setoid Key (Key.of_node n))
        (SearchTree.key_set.{u,v,max v w,k} BinTree Key tr)) := by
  have hnode (root : Node.t) (l r : BinTree.t) (q : Key.t) :=
    SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key root l r q
  have hempty (q : Key.t) := SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key q
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro q
    rw [insert_empty.{u,v,max u w,k}]
    simp only [hnode, hempty,
      KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Empty, false_or, or_false]
  · intro n0 l ihl r ihr q
    rcases Key.lt_total (Key.of_node n) (Key.of_node n0) with hlt | heq | hgt
    · rw [insert_make_tree_lt.{u,v,max u w,k} BinTree Key n n0 l r hlt]
      simp only [hnode, ihl q, KEY_NOTAIION_SIG.Union]
      grind only
    · rw [insert_make_tree_eq.{u,v,max u w,k} BinTree Key n n0 l r heq]
      have he : Key.eq q (Key.of_node n) ↔ Key.eq q (Key.of_node n0) := by
        constructor <;> intro h <;> key_order Key
      simp only [hnode, KEY_NOTAIION_SIG.Union, Sets_singleton_setoid, he]
      grind only
    · rw [insert_make_tree_gt.{u,v,max u w,k} BinTree Key n n0 l r hgt]
      simp only [hnode, ihr q, KEY_NOTAIION_SIG.Union]
      grind only

attribute [local instance] Sets_singleton_setoid_congr
attribute [local instance] keys_keys_lt_congr

theorem insert_SearchTree (tr : BinTree.t) (n : Node.t)
    (h : SearchTree.SearchTree.{u,v,max v w,k} BinTree Key tr) :
    SearchTree.SearchTree.{u,v,max v w,k} BinTree Key
      (insert.{u,v,max u w,k} BinTree Key n tr) := by
  revert tr n
  refine BinTree.t_ind _ ?_ ?_
  · intro n _
    rw [insert_empty.{u,v,max u w,k}, SearchTree.SearchTree_make_tree]
    refine ⟨?_, ?_, SearchTree.SearchTree_empty _ _, SearchTree.SearchTree_empty _ _⟩
    · intro q hq
      exact ((SearchTree.key_set_empty BinTree Key q).mp hq).elim
    · intro q hq
      exact ((SearchTree.key_set_empty BinTree Key q).mp hq).elim
  · intro root l ihl r ihr n hs
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key root l r).mp hs
    rcases Key.lt_total (Key.of_node n) (Key.of_node root) with hlt | heq | hgt
    · rw [insert_make_tree_lt.{u,v,max u w,k} BinTree Key n root l r hlt,
        SearchTree.SearchTree_make_tree]
      refine ⟨?_, hright, ihl n hsl, hsr⟩
      intro q hq
      rcases (insert_key_set BinTree Key n l q).mp hq with he | hold
      · change Key.eq q (Key.of_node n) at he
        key_order Key
      · exact hleft q hold
    · rw [insert_make_tree_eq.{u,v,max u w,k} BinTree Key n root l r heq,
        SearchTree.SearchTree_make_tree]
      refine ⟨?_, ?_, hsl, hsr⟩
      · intro q hq
        have := hleft q hq
        key_order Key
      · intro q hq
        have := hright q hq
        key_order Key
    · rw [insert_make_tree_gt.{u,v,max u w,k} BinTree Key n root l r hgt,
        SearchTree.SearchTree_make_tree]
      refine ⟨hleft, ?_, hsl, ihr n hsr⟩
      intro q hq
      rcases (insert_key_set BinTree Key n r q).mp hq with he | hold
      · change Key.eq q (Key.of_node n) at he
        key_order Key
      · exact hright q hold

theorem insert_Abs (Value : VALUE_SIG.{u,a} Node) (tr : BinTree.t)
    (m : Key.t → Option Value.t) (n : Node.t)
    (hs : SearchTree.SearchTree.{u,v,max v w,k} BinTree Key tr)
    (ha : Abstraction.Abs.{u,v,max v w,k,a} BinTree Key Value tr m) :
    Abstraction.Abs.{u,v,max v w,k,a} BinTree Key Value
      (insert.{u,v,max u w,k} BinTree Key n tr)
      (MAP_SIG.insert Key Value (Key.of_node n) (Value.of_node n) m) := by
  intro q val
  rw [MapFacts.insert_iff, ha q val]
  clear ha m
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _
    rw [insert_empty.{u,v,max u w,k}]
    simp only [Abstraction.tree_kv_make_tree_iff, Abstraction.tree_kv_empty_iff]
    grind only
  · intro root l ihl r ihr hs
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key root l r).mp hs
    rcases Key.lt_total (Key.of_node n) (Key.of_node root) with hlt | heq | hgt
    · rw [insert_make_tree_lt.{u,v,max u w,k} BinTree Key n root l r hlt]
      rw [Abstraction.tree_kv_make_tree_iff, Abstraction.tree_kv_make_tree_iff, ← ihl hsl]
      have hroot : Key.eq q (Key.of_node root) → ¬Key.eq q (Key.of_node n) := by
        intro he hn
        key_order Key
      have hr : Abstraction.tree_kv.{u,v,max v w,k,a} BinTree Key Value r q val → ¬Key.eq q (Key.of_node n) := by
        intro hv hn
        have := hright q (Abstraction.tree_kv_key_set.{u,v,max v w,k,a} BinTree Key Value r q val hv)
        key_order Key
      by_cases hq : Key.eq q (Key.of_node n) <;> simp_all
    · rw [insert_make_tree_eq.{u,v,max u w,k} BinTree Key n root l r heq]
      rw [Abstraction.tree_kv_make_tree_iff, Abstraction.tree_kv_make_tree_iff]
      have he : Key.eq q (Key.of_node n) ↔ Key.eq q (Key.of_node root) := by
        constructor <;> intro h <;> key_order Key
      have hl : Abstraction.tree_kv.{u,v,max v w,k,a} BinTree Key Value l q val → ¬Key.eq q (Key.of_node root) := by
        intro hv hn
        have := hleft q (Abstraction.tree_kv_key_set.{u,v,max v w,k,a} BinTree Key Value l q val hv)
        key_order Key
      have hr : Abstraction.tree_kv.{u,v,max v w,k,a} BinTree Key Value r q val → ¬Key.eq q (Key.of_node root) := by
        intro hv hn
        have := hright q (Abstraction.tree_kv_key_set.{u,v,max v w,k,a} BinTree Key Value r q val hv)
        key_order Key
      by_cases hq : Key.eq q (Key.of_node n) <;> simp_all
    · rw [insert_make_tree_gt.{u,v,max u w,k} BinTree Key n root l r hgt]
      rw [Abstraction.tree_kv_make_tree_iff, Abstraction.tree_kv_make_tree_iff, ← ihr hsr]
      have hroot : Key.eq q (Key.of_node root) → ¬Key.eq q (Key.of_node n) := by
        intro he hn
        key_order Key
      have hl : Abstraction.tree_kv.{u,v,max v w,k,a} BinTree Key Value l q val → ¬Key.eq q (Key.of_node n) := by
        intro hv hn
        have := hleft q (Abstraction.tree_kv_key_set.{u,v,max v w,k,a} BinTree Key Value l q val hv)
        key_order Key
      by_cases hq : Key.eq q (Key.of_node n) <;> simp_all
end Semantics

end AUXLib.BinaryTree.BinTreeInsert
