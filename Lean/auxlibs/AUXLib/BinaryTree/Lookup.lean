import AUXLib.BinaryTree.Abstraction

/- Corresponds to auxlibs/BinaryTree.v:1372-1479 (BinTreeLookup). -/
namespace AUXLib.BinaryTree.BinTreeLookup

open KEY_NOTAIION_SIG
universe u v w k a

section Lookup
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u, v, max a w} Node)
  (Key : KEY_SIG.{u, k} Node) (Value : VALUE_SIG.{u, a} Node)

-- Lift only the result of the source recursor to its independent motive level.
def look_up (key : Key.t) : BinTree.t → Option Value.t :=
  fun tr => (BinTree.t_rect (fun _ => ULift.{w} (Option Value.t)) ⟨none⟩
    (fun n _ tr_l _ tr_r =>
      match Key.dec key (Key.of_node n) with
      | .inleft (.left _) => tr_l
      | .inright _ => ⟨some (Value.of_node n)⟩
      | .inleft (.right _) => tr_r) tr).down

theorem look_up_empty (n : Key.t) : look_up BinTree Key Value n BinTree.empty = none := by
  unfold look_up
  rw [BinTree.t_rect_empty]

theorem look_up_make_tree_lt (n0 : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt n0 (Key.of_node n)) :
    look_up BinTree Key Value n0 (BinTree.make_tree n l r) = look_up BinTree Key Value n0 l := by
  unfold look_up
  rw [BinTree.t_rect_make_tree]
  cases Key.dec n0 (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left _ => rfl
    | right hgt => exfalso; key_order Key
  | inright he => exfalso; key_order Key

theorem look_up_make_tree_eq (n0 : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.eq n0 (Key.of_node n)) :
    look_up BinTree Key Value n0 (BinTree.make_tree n l r) = some (Value.of_node n) := by
  unfold look_up
  rw [BinTree.t_rect_make_tree]
  cases Key.dec n0 (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left hlt => exfalso; key_order Key
    | right hgt => exfalso; key_order Key
  | inright _ => rfl

theorem look_up_make_tree_gt (n0 : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n) n0) :
    look_up BinTree Key Value n0 (BinTree.make_tree n l r) = look_up BinTree Key Value n0 r := by
  unfold look_up
  rw [BinTree.t_rect_make_tree]
  cases Key.dec n0 (Key.of_node n) with
  | inleft hdec => cases hdec with
    | left hlt => exfalso; key_order Key
    | right _ => rfl
  | inright he => exfalso; key_order Key
end Lookup

attribute [local instance] Sets_singleton_setoid_congr
attribute [local instance] keys_keys_lt_congr

theorem look_up_Correctness {Node : NODE_SIG.{u}}
    (BinTree : BIN_TREE_SIG.{u, v, max u a w} Node)
    (Key : KEY_SIG.{u, k} Node) (Value : VALUE_SIG.{u, a} Node)
    (tr : BinTree.t) (m : Key.t → Option Value.t) (n : Key.t)
    (hs : SearchTree.SearchTree.{u,v,max a w,k} BinTree Key tr)
    (ha : Abstraction.Abs.{u,v,max a w,k,a} BinTree Key Value tr m)
    (hm : ∀ k1 k2, Key.eq k1 k2 → m k1 = m k2) :
    look_up.{u,v,max u w,k,a} BinTree Key Value n tr = m n := by
  revert tr m n
  refine BinTree.t_ind _ ?_ ?_
  · intro m n hs ha hm
    rw [look_up_empty.{u,v,max u w,k,a}]
    exact (Abstraction.Abs_empty_inv.{u,v,max a w,k,a} BinTree Key Value m ha n).symm
  · intro node l ihl r ihr m n hs ha hm
    obtain ⟨hal, har, hnode⟩ := Abstraction.Abs_make_tree_revert.{u,v,max a w,k,a} BinTree Key Value node l r m hs ha
    obtain ⟨_, _, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree.{u,v,max a w,k} BinTree Key node l r).mp hs
    rcases Key.lt_total n (Key.of_node node) with hlt | heq | hgt
    · rw [look_up_make_tree_lt.{u,v,max u w,k,a} BinTree Key Value n node l r hlt]
      rw [ihl _ n hsl hal, MapFacts.filter_lt_eq Key Value m _ n hlt]
      intro k1 k2 he
      unfold MAP_SIG.filter_lt
      cases Key.lt_ge_dec k1 (Key.of_node node) with
      | left h1 => cases Key.lt_ge_dec k2 (Key.of_node node) with
        | left _ => exact hm k1 k2 he
        | right h2 => exfalso; key_order Key
      | right h1 => cases Key.lt_ge_dec k2 (Key.of_node node) with
        | left h2 => exfalso; key_order Key
        | right _ => rfl
    · rw [look_up_make_tree_eq.{u,v,max u w,k,a} BinTree Key Value n node l r heq, ← hnode]
      exact (hm n (Key.of_node node) heq).symm
    · rw [look_up_make_tree_gt.{u,v,max u w,k,a} BinTree Key Value n node l r hgt]
      rw [ihr _ n hsr har, MapFacts.filter_gt_eq Key Value m _ n hgt]
      intro k1 k2 he
      unfold MAP_SIG.filter_gt
      cases Key.gt_le_dec k1 (Key.of_node node) with
      | left h1 => cases Key.gt_le_dec k2 (Key.of_node node) with
        | left _ => exact hm k1 k2 he
        | right h2 => exfalso; key_order Key
      | right h1 => cases Key.gt_le_dec k2 (Key.of_node node) with
        | left h2 => exfalso; key_order Key
        | right _ => rfl

end AUXLib.BinaryTree.BinTreeLookup
