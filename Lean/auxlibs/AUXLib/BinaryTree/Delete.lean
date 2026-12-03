import AUXLib.BinaryTree.Abstraction

/- Corresponds to auxlibs/BinaryTree.v:1719-3298 (BinTreeDelete). -/
namespace AUXLib.BinaryTree.BinTreeDelete

open KEY_NOTAIION_SIG
universe u v w k a

section Definitions
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u,v,max v w} Node)
  (Key : KEY_SIG.{u,k} Node)

def tree_pre_merge (tr1 tr2 : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{w} (BinTree.t → BinTree.t)) ⟨id⟩
    (fun n l _ _ rr => ⟨fun tr => BinTree.make_tree n l (rr.down tr)⟩) tr1).down tr2

def delete (key0 : Key.t) (tr : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{w} BinTree.t) ⟨BinTree.empty⟩
    (fun n l dl r dr =>
      match Key.dec key0 (Key.of_node n) with
      | .inleft (.left _) => ⟨BinTree.make_tree n dl.down r⟩
      | .inright _ => ⟨tree_pre_merge BinTree l r⟩
      | .inleft (.right _) => ⟨BinTree.make_tree n l dr.down⟩) tr).down

def delete_min (tr : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{w} BinTree.t) ⟨BinTree.empty⟩
    (fun n l dl r _ => BinTree.t_caset (fun _ => ULift.{w} BinTree.t) ⟨r⟩
      (fun _ _ _ => ⟨BinTree.make_tree n dl.down r⟩) l) tr).down

def pushdown_left (tl tr : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{w} BinTree.t) ⟨tl⟩
    (fun n _ dl r _ => ⟨BinTree.make_tree n dl.down r⟩) tr).down

def pushdown_delete (key0 : Key.t) (tr : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{w} BinTree.t) ⟨BinTree.empty⟩
    (fun n l dl r dr =>
      match Key.dec key0 (Key.of_node n) with
      | .inleft (.left _) => ⟨BinTree.make_tree n dl.down r⟩
      | .inright _ => ⟨pushdown_left BinTree l r⟩
      | .inleft (.right _) => ⟨BinTree.make_tree n l dr.down⟩) tr).down

theorem tree_pre_merge_empty (tr : BinTree.t) :
    tree_pre_merge BinTree BinTree.empty tr = tr := by
  unfold tree_pre_merge
  rw [BinTree.t_rect_empty]
  rfl

theorem tree_pre_merge_maketree (n : Node.t) (l r tr : BinTree.t) :
    tree_pre_merge BinTree (BinTree.make_tree n l r) tr =
      BinTree.make_tree n l (tree_pre_merge BinTree r tr) := by
  unfold tree_pre_merge
  rw [BinTree.t_rect_make_tree]

theorem delete_empty (n : Key.t) : delete BinTree Key n BinTree.empty = BinTree.empty := by
  unfold delete
  rw [BinTree.t_rect_empty]

theorem delete_make_tree_lt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt key (Key.of_node n)) :
    delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n (delete BinTree Key key l) r := by
  unfold delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => rfl
    | right _ => exfalso; key_order Key
  | inright _ => exfalso; key_order Key

theorem delete_make_tree_eq (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.eq key (Key.of_node n)) :
    delete BinTree Key key (BinTree.make_tree n l r) = tree_pre_merge BinTree l r := by
  unfold delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => exfalso; key_order Key
  | inright _ => rfl

theorem delete_make_tree_gt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n) key) :
    delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n l (delete BinTree Key key r) := by
  unfold delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => rfl
  | inright _ => exfalso; key_order Key

theorem delete_min_empty : delete_min BinTree BinTree.empty = BinTree.empty := by
  unfold delete_min
  rw [BinTree.t_rect_empty]

theorem delete_min_size_1 (n : Node.t) (r : BinTree.t) :
    delete_min BinTree (BinTree.make_tree n BinTree.empty r) = r := by
  unfold delete_min
  rw [BinTree.t_rect_make_tree, BinTree.t_caset_empty]

theorem delete_min_make_tree (n0 : Node.t) (r0 : BinTree.t) (n1 : Node.t) (l1 r1 : BinTree.t) :
    delete_min BinTree (BinTree.make_tree n0 (BinTree.make_tree n1 l1 r1) r0) =
      BinTree.make_tree n0 (delete_min BinTree (BinTree.make_tree n1 l1 r1)) r0 := by
  unfold delete_min
  rw [BinTree.t_rect_make_tree, BinTree.t_caset_make_tree]

theorem pushdown_left_empty (tl : BinTree.t) : pushdown_left BinTree tl BinTree.empty = tl := by
  unfold pushdown_left
  rw [BinTree.t_rect_empty]

theorem pushdown_delete_empty (n : Key.t) :
    pushdown_delete BinTree Key n BinTree.empty = BinTree.empty := by
  unfold pushdown_delete
  rw [BinTree.t_rect_empty]

theorem pushdown_left_make_tree (n : Node.t) (l1 l2 r : BinTree.t) :
    pushdown_left BinTree l1 (BinTree.make_tree n l2 r) =
      BinTree.make_tree n (pushdown_left BinTree l1 l2) r := by
  unfold pushdown_left
  rw [BinTree.t_rect_make_tree]

theorem pushdown_delete_make_tree_lt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt key (Key.of_node n)) :
    pushdown_delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n (pushdown_delete BinTree Key key l) r := by
  unfold pushdown_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => rfl
    | right _ => exfalso; key_order Key
  | inright _ => exfalso; key_order Key

theorem pushdown_delete_make_tree_eq (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.eq key (Key.of_node n)) :
    pushdown_delete BinTree Key key (BinTree.make_tree n l r) = pushdown_left BinTree l r := by
  unfold pushdown_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => exfalso; key_order Key
  | inright _ => rfl

theorem pushdown_delete_make_tree_gt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n) key) :
    pushdown_delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n l (pushdown_delete BinTree Key key r) := by
  unfold pushdown_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => rfl
  | inright _ => exfalso; key_order Key
end Definitions

section MinNode
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u,v,max u w} Node)

def min_node (n0 : Node.t) (tr : BinTree.t) : Node.t :=
  (BinTree.t_rect (fun _ => ULift.{w} Node.t) ⟨n0⟩
    (fun n l dl _ _ => BinTree.t_caset (fun _ => ULift.{w} Node.t) ⟨n⟩
      (fun _ _ _ => dl) l) tr).down

theorem min_node_empty (n : Node.t) : min_node BinTree n BinTree.empty = n := by
  unfold min_node
  rw [BinTree.t_rect_empty]

theorem min_node_size_1 (n n0 : Node.t) (r : BinTree.t) :
    min_node BinTree n (BinTree.make_tree n0 BinTree.empty r) = n0 := by
  unfold min_node
  rw [BinTree.t_rect_make_tree, BinTree.t_caset_empty]

theorem min_node_make_tree (n n0 n1 : Node.t) (l1 r1 r : BinTree.t) :
    min_node BinTree n (BinTree.make_tree n0 (BinTree.make_tree n1 l1 r1) r) =
      min_node BinTree n (BinTree.make_tree n1 l1 r1) := by
  unfold min_node
  rw [BinTree.t_rect_make_tree, BinTree.t_caset_make_tree]

theorem min_node_same_def (n0 n1 n : Node.t) (l r : BinTree.t) :
    min_node BinTree n0 (BinTree.make_tree n l r) =
      min_node BinTree n1 (BinTree.make_tree n l r) := by
  revert n r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro n r; rw [min_node_size_1, min_node_size_1]
  · intro nl ll ihl rl _ n r
    rw [min_node_make_tree, min_node_make_tree]
    exact ihl nl rl
end MinNode

section Swap
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u,v,max u v w} Node)
  (Key : KEY_SIG.{u,k} Node)

def swap_delete (key0 : Key.t) (tr : BinTree.t) : BinTree.t :=
  (BinTree.t_rect (fun _ => ULift.{max u w} BinTree.t) ⟨BinTree.empty⟩
    (fun n l dl r dr =>
      match Key.dec key0 (Key.of_node n) with
      | .inleft (.left _) => ⟨BinTree.make_tree n dl.down r⟩
      | .inright _ => BinTree.t_caset (fun _ => ULift.{max u w} BinTree.t) ⟨l⟩
          (fun _ _ _ => BinTree.t_caset (fun _ => ULift.{max u w} BinTree.t) ⟨r⟩
            (fun _ _ _ => ⟨BinTree.make_tree (min_node.{u,v,max v w} BinTree n r) l
              (delete_min.{u,v,max u w} BinTree r)⟩) l) r
      | .inleft (.right _) => ⟨BinTree.make_tree n l dr.down⟩) tr).down

theorem swap_delete_empty (n : Key.t) : swap_delete BinTree Key n BinTree.empty = BinTree.empty := by
  unfold swap_delete
  rw [BinTree.t_rect_empty]

theorem swap_delete_make_tree_lt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt key (Key.of_node n)) :
    swap_delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n (swap_delete BinTree Key key l) r := by
  unfold swap_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => rfl
    | right _ => exfalso; key_order Key
  | inright _ => exfalso; key_order Key

theorem swap_delete_make_tree_eq_r_empty (key : Key.t) (n : Node.t) (l : BinTree.t)
    (h : Key.eq key (Key.of_node n)) :
    swap_delete BinTree Key key (BinTree.make_tree n l BinTree.empty) = l := by
  unfold swap_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => exfalso; key_order Key
  | inright _ => rw [BinTree.t_caset_empty]

theorem swap_delete_make_tree_eq_l_empty (key : Key.t) (n : Node.t) (r : BinTree.t)
    (h : Key.eq key (Key.of_node n)) :
    swap_delete BinTree Key key (BinTree.make_tree n BinTree.empty r) = r := by
  revert r
  refine BinTree.t_ind _ ?_ ?_
  · exact swap_delete_make_tree_eq_r_empty BinTree Key key n _ h
  · intro nr lr _ rr _
    unfold swap_delete
    rw [BinTree.t_rect_make_tree]
    cases Key.dec key (Key.of_node n) with
    | inleft hd => cases hd with
      | left _ => exfalso; key_order Key
      | right _ => exfalso; key_order Key
    | inright _ => rw [BinTree.t_caset_make_tree, BinTree.t_caset_empty]

theorem swap_delete_make_tree_eq (key : Key.t) (n n1 : Node.t) (l1 r1 : BinTree.t)
    (n2 : Node.t) (l2 r2 : BinTree.t) (h : Key.eq key (Key.of_node n)) :
    swap_delete BinTree Key key (BinTree.make_tree n (BinTree.make_tree n1 l1 r1)
      (BinTree.make_tree n2 l2 r2)) =
    BinTree.make_tree (min_node.{u,v,max v w} BinTree n (BinTree.make_tree n2 l2 r2))
      (BinTree.make_tree n1 l1 r1) (delete_min.{u,v,max u w} BinTree (BinTree.make_tree n2 l2 r2)) := by
  unfold swap_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => exfalso; key_order Key
  | inright _ => rw [BinTree.t_caset_make_tree, BinTree.t_caset_make_tree]

theorem swap_delete_make_tree_gt (key : Key.t) (n : Node.t) (l r : BinTree.t)
    (h : Key.lt (Key.of_node n) key) :
    swap_delete BinTree Key key (BinTree.make_tree n l r) =
      BinTree.make_tree n l (swap_delete BinTree Key key r) := by
  unfold swap_delete
  rw [BinTree.t_rect_make_tree]
  cases Key.dec key (Key.of_node n) with
  | inleft hd => cases hd with
    | left _ => exfalso; key_order Key
    | right _ => rfl
  | inright _ => exfalso; key_order Key
end Swap

section Semantics
variable {Node : NODE_SIG.{u}} (BinTree : BIN_TREE_SIG.{u,v,max u v w} Node)
  (Key : KEY_SIG.{u,k} Node)

set_option quotPrecheck false
set_option hygiene false in
local notation "keys" => SearchTree.key_set.{u,v,max v w,k} BinTree Key
set_option hygiene false in
local notation "bst" => SearchTree.SearchTree.{u,v,max v w,k} BinTree Key
set_option hygiene false in
local notation "pre" => tree_pre_merge.{u,v,max u w} BinTree
set_option hygiene false in
local notation "push" => pushdown_left.{u,v,max u w} BinTree
set_option hygiene false in
local notation "del" => delete.{u,v,max u w,k} BinTree Key
set_option hygiene false in
local notation "pdel" => pushdown_delete.{u,v,max u w,k} BinTree Key
set_option hygiene false in
local notation "dmin" => delete_min.{u,v,max u w} BinTree
set_option hygiene false in
local notation "mn" => min_node.{u,v,max v w} BinTree
local notation "swap" => swap_delete BinTree Key
set_option quotPrecheck true

attribute [local instance] Sets_singleton_setoid_congr
attribute [local instance] keys_keys_lt_congr
attribute [local instance] keys_key_lt_congr
attribute [local instance] key_keys_lt_congr

theorem tree_pre_merge_key_set (tr1 tr2 : BinTree.t) :
    SetEquiv Key (keys (pre tr1 tr2)) (Union Key (keys tr1) (keys tr2)) := by
  have hn := SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key
  revert tr2
  revert tr1
  refine BinTree.t_ind _ ?_ ?_
  · intro tr2 q
    rw [tree_pre_merge_empty]
    simp only [KEY_NOTAIION_SIG.Union, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key q,
      KEY_NOTAIION_SIG.Empty, false_or]
  · intro n l _ r ihr tr2 q
    rw [tree_pre_merge_maketree]
    simp only [hn n l (pre r tr2) q, hn n l r q, KEY_NOTAIION_SIG.Union, ihr tr2 q]
    grind only

theorem pushdown_left_key_set (tl tr : BinTree.t) :
    SetEquiv Key (keys (push tl tr)) (Union Key (keys tl) (keys tr)) := by
  have hn := SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro q
    rw [pushdown_left_empty]
    simp only [KEY_NOTAIION_SIG.Union, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key q,
      KEY_NOTAIION_SIG.Empty, or_false]
  · intro n l ihl r _ q
    rw [pushdown_left_make_tree]
    simp only [hn n (push tl l) r q, hn n l r q, KEY_NOTAIION_SIG.Union, ihl q]
    grind only

theorem tree_pre_merge_SearchTree (tr1 tr2 : BinTree.t)
    (ho : keys_keys_lt Key (keys tr1) (keys tr2)) (h1 : bst tr1) (h2 : bst tr2) :
    bst (pre tr1 tr2) := by
  revert ho h1 h2
  revert tr2
  revert tr1
  refine BinTree.t_ind _ ?_ ?_
  · intro tr2 _ _ h2; simpa only [tree_pre_merge_empty] using h2
  · intro n l _ r ihr tr2 ho hs h2
    obtain ⟨hl, hr, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs
    rw [tree_pre_merge_maketree, SearchTree.SearchTree_make_tree]
    refine ⟨hl, ?_, hsl, ihr tr2 ?_ hsr h2⟩
    · intro q hq
      rcases (tree_pre_merge_key_set BinTree Key r tr2 q).mp hq with hq | hq
      · exact hr q hq
      · apply ho (Key.of_node n) q _ hq
        exact (SearchTree.key_set_make_tree BinTree Key n l r _).mpr (Or.inl (Or.inr (Key.eq_equiv.refl _)))
    · intro q z hq hz
      exact ho q z ((SearchTree.key_set_make_tree BinTree Key n l r q).mpr (Or.inr hq)) hz

theorem pushdown_left_SearchTree (tl tr : BinTree.t) (hl : bst tl) (hr : bst tr)
    (ho : keys_keys_lt Key (keys tl) (keys tr)) : bst (push tl tr) := by
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _ _; simpa only [pushdown_left_empty] using hl
  · intro n l ihl r _ hs ho
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs
    rw [pushdown_left_make_tree, SearchTree.SearchTree_make_tree]
    refine ⟨?_, hright, ihl hsl ?_, hsr⟩
    · intro q hq
      rcases (pushdown_left_key_set BinTree Key tl l q).mp hq with hq | hq
      · apply ho q (Key.of_node n) hq
        exact (SearchTree.key_set_make_tree BinTree Key n l r _).mpr (Or.inl (Or.inr (Key.eq_equiv.refl _)))
      · exact hleft q hq
    · intro q z hq hz
      exact ho q z hq ((SearchTree.key_set_make_tree BinTree Key n l r z).mpr (Or.inl (Or.inl hz)))

-- The three algorithms share only their recursive correctness argument.
-- Their executable recursors and root-replacement operations remain distinct.
private theorem deletion_keys (D : Key.t → BinTree.t → BinTree.t)
    (he : ∀ q, D q BinTree.empty = BinTree.empty)
    (hl : ∀ q n l r, Key.lt q (Key.of_node n) →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n (D q l) r)
    (hr : ∀ q n l r, Key.lt (Key.of_node n) q →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n l (D q r))
    (hh : ∀ q n l r, Key.eq q (Key.of_node n) → bst (BinTree.make_tree n l r) →
      SetEquiv Key (keys (D q (BinTree.make_tree n l r))) (Union Key (keys l) (keys r)))
    (q : Key.t) (tr : BinTree.t) (hs : bst tr) :
    SetEquiv Key (keys (D q tr)) (Intersect Key (fun x => ¬Sets_singleton_setoid Key q x) (keys tr)) := by
  have hn := SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _ x
    rw [he]
    simp only [KEY_NOTAIION_SIG.Intersect, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key x,
      KEY_NOTAIION_SIG.Empty, and_false]
  · intro n l ihl r ihr hs x
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs
    rcases Key.lt_total q (Key.of_node n) with hlt | heq | hgt
    · rw [hl q n l r hlt]
      have hroot : Key.eq x (Key.of_node n) → ¬Key.eq x q := by
        intro hx hq; key_order Key
      have hright' : keys r x → ¬Key.eq x q := by
        intro hx hq; have := hright x hx; key_order Key
      simp only [hn n (D q l) r x, hn n l r x, KEY_NOTAIION_SIG.Union,
        KEY_NOTAIION_SIG.Intersect, Sets_singleton_setoid, ihl hsl x]
      by_cases hx : Key.eq x q <;> simp_all [Sets_singleton_setoid]
    · have hhead : keys (D q (BinTree.make_tree n l r)) x ↔ keys l x ∨ keys r x := hh q n l r heq hs x
      rw [hhead]
      have hroot : Key.eq x (Key.of_node n) ↔ Key.eq x q := by
        constructor <;> intro hx <;> key_order Key
      have hleft' : keys l x → ¬Key.eq x q := by
        intro hx hq; have := hleft x hx; key_order Key
      have hright' : keys r x → ¬Key.eq x q := by
        intro hx hq; have := hright x hx; key_order Key
      simp only [hn n l r x, KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Intersect, Sets_singleton_setoid]
      by_cases hx : Key.eq x q <;> simp_all
    · rw [hr q n l r hgt]
      have hroot : Key.eq x (Key.of_node n) → ¬Key.eq x q := by
        intro hx hq; key_order Key
      have hleft' : keys l x → ¬Key.eq x q := by
        intro hx hq; have := hleft x hx; key_order Key
      simp only [hn n l (D q r) x, hn n l r x, KEY_NOTAIION_SIG.Union,
        KEY_NOTAIION_SIG.Intersect, Sets_singleton_setoid, ihr hsr x]
      by_cases hx : Key.eq x q <;> simp_all [Sets_singleton_setoid]

theorem delete_key_set (n : Key.t) (tr : BinTree.t) (hs : bst tr) :
    SetEquiv Key (keys (del n tr)) (Intersect Key (fun q => ¬Sets_singleton_setoid Key n q) (keys tr)) :=
  deletion_keys BinTree Key del (delete_empty BinTree Key) (delete_make_tree_lt BinTree Key)
    (delete_make_tree_gt BinTree Key)
    (fun q n l r h _ => by rw [delete_make_tree_eq BinTree Key q n l r h]; exact tree_pre_merge_key_set BinTree Key l r)
    n tr hs

theorem pushdown_delete_key_set (n : Key.t) (tr : BinTree.t) (hs : bst tr) :
    SetEquiv Key (keys (pdel n tr)) (Intersect Key (fun q => ¬Sets_singleton_setoid Key n q) (keys tr)) :=
  deletion_keys BinTree Key pdel (pushdown_delete_empty BinTree Key) (pushdown_delete_make_tree_lt BinTree Key)
    (pushdown_delete_make_tree_gt BinTree Key)
    (fun q n l r h _ => by rw [pushdown_delete_make_tree_eq BinTree Key q n l r h]; exact pushdown_left_key_set BinTree Key l r)
    n tr hs

private theorem deletion_bst (D : Key.t → BinTree.t → BinTree.t)
    (he : ∀ q, D q BinTree.empty = BinTree.empty)
    (hl : ∀ q n l r, Key.lt q (Key.of_node n) →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n (D q l) r)
    (hr : ∀ q n l r, Key.lt (Key.of_node n) q →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n l (D q r))
    (hk : ∀ q tr, bst tr → ∀ x, keys (D q tr) x → keys tr x)
    (hh : ∀ q n l r, Key.eq q (Key.of_node n) → bst (BinTree.make_tree n l r) →
      bst (D q (BinTree.make_tree n l r))) (tr : BinTree.t) (q : Key.t) (hs : bst tr) : bst (D q tr) := by
  revert tr q
  refine BinTree.t_ind _ ?_ ?_
  · intro q _; rw [he]; exact SearchTree.SearchTree_empty BinTree Key
  · intro n l ihl r ihr q hs
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs
    rcases Key.lt_total q (Key.of_node n) with hlt | heq | hgt
    · rw [hl q n l r hlt, SearchTree.SearchTree_make_tree]
      exact ⟨fun x hx => hleft x (hk q l hsl x hx), hright, ihl q hsl, hsr⟩
    · exact hh q n l r heq hs
    · rw [hr q n l r hgt, SearchTree.SearchTree_make_tree]
      exact ⟨hleft, fun x hx => hright x (hk q r hsr x hx), hsl, ihr q hsr⟩

theorem delete_SearchTree (tr : BinTree.t) (n : Key.t) (hs : bst tr) : bst (del n tr) := by
  apply deletion_bst BinTree Key del (delete_empty BinTree Key) (delete_make_tree_lt BinTree Key)
    (delete_make_tree_gt BinTree Key) (fun q t ht x hx => ((delete_key_set BinTree Key q t ht x).mp hx).2)
    _ tr n hs
  intro q n l r he h
  rw [delete_make_tree_eq BinTree Key q n l r he]
  obtain ⟨hl, hr, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp h
  apply tree_pre_merge_SearchTree BinTree Key l r _ hsl hsr
  intro x y hx hy
  have := hl x hx
  have := hr y hy
  key_order Key

theorem pushdown_delete_SearchTree (tr : BinTree.t) (n : Key.t) (hs : bst tr) : bst (pdel n tr) := by
  apply deletion_bst BinTree Key pdel (pushdown_delete_empty BinTree Key) (pushdown_delete_make_tree_lt BinTree Key)
    (pushdown_delete_make_tree_gt BinTree Key) (fun q t ht x hx => ((pushdown_delete_key_set BinTree Key q t ht x).mp hx).2)
    _ tr n hs
  intro q n l r he h
  rw [pushdown_delete_make_tree_eq BinTree Key q n l r he]
  obtain ⟨hl, hr, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp h
  apply pushdown_left_SearchTree BinTree Key l r hsl hsr
  intro x y hx hy
  have := hl x hx
  have := hr y hy
  key_order Key

theorem min_node_set_in_tree (n0 n : Node.t) (l r : BinTree.t) :
    ∀ q, Sets_singleton_setoid Key (Key.of_node (mn n0 (BinTree.make_tree n l r))) q →
      keys (BinTree.make_tree n l r) q := by
  revert n r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro n r q hq
    rw [min_node_size_1] at hq
    exact (SearchTree.key_set_make_tree BinTree Key n _ r q).mpr (Or.inl (Or.inr hq))
  · intro nl ll ihl rl _ n r q hq
    rw [min_node_make_tree] at hq
    exact (SearchTree.key_set_make_tree BinTree Key n _ r q).mpr (Or.inl (Or.inl (ihl nl rl q hq)))

theorem min_node_in_tree (n0 n : Node.t) (l r : BinTree.t) :
    keys (BinTree.make_tree n l r) (Key.of_node (mn n0 (BinTree.make_tree n l r))) :=
  min_node_set_in_tree BinTree Key n0 n l r _ (Key.eq_equiv.refl _)

theorem min_node_lt (n0 n : Node.t) (l r : BinTree.t) (hs : bst (BinTree.make_tree n l r)) :
    key_keys_lt Key (Key.of_node (mn n0 (BinTree.make_tree n l r)))
      (keys (dmin (BinTree.make_tree n l r))) := by
  revert n r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro n r hs
    rw [min_node_size_1, delete_min_size_1]
    exact ((SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs).2.1
  · intro nl ll ihl rl _ n r hs
    obtain ⟨hl, hr, hsl, _⟩ := (SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs
    rw [min_node_make_tree, delete_min_make_tree]
    have hmin := hl _ (min_node_in_tree BinTree Key n0 nl ll rl)
    intro q hq
    rcases (SearchTree.key_set_make_tree BinTree Key n _ r q).mp hq with (hq | hq) | hq
    · exact ihl nl rl hsl q hq
    · change Key.eq q (Key.of_node n) at hq
      key_order Key
    · have := hr q hq
      key_order Key

theorem delete_min_key_set (n : Node.t) (l r : BinTree.t) (hs : bst (BinTree.make_tree n l r)) :
    SetEquiv Key (keys (dmin (BinTree.make_tree n l r)))
      (Intersect Key (keys (BinTree.make_tree n l r))
        (fun q => ¬Sets_singleton_setoid Key (Key.of_node (mn n (BinTree.make_tree n l r))) q)) := by
  have hn := SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key
  revert n r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro n r hs q
    obtain ⟨_, hr, _, _⟩ := (SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs
    rw [delete_min_size_1, min_node_size_1]
    have hne : keys r q → ¬Key.eq q (Key.of_node n) := by
      intro hq he; have := hr q hq; key_order Key
    simp only [hn n BinTree.empty r q, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key q,
      KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Empty, KEY_NOTAIION_SIG.Intersect, Sets_singleton_setoid, false_or]
    by_cases hq : Key.eq q (Key.of_node n) <;> simp_all
  · intro nl ll ihl rl _ n r hs q
    obtain ⟨hl, hr, hsl, _⟩ := (SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs
    rw [delete_min_make_tree, min_node_make_tree, min_node_same_def BinTree n nl nl ll rl]
    have hmin := hl _ (min_node_in_tree BinTree Key nl nl ll rl)
    have hroot : Key.eq q (Key.of_node n) → ¬Key.eq q (Key.of_node (mn nl (BinTree.make_tree nl ll rl))) := by
      intro hq he; key_order Key
    have hright : keys r q → ¬Key.eq q (Key.of_node (mn nl (BinTree.make_tree nl ll rl))) := by
      intro hq he; have := hr q hq; key_order Key
    simp only [hn n (dmin (BinTree.make_tree nl ll rl)) r q, hn n (BinTree.make_tree nl ll rl) r q,
      KEY_NOTAIION_SIG.Union, KEY_NOTAIION_SIG.Intersect, Sets_singleton_setoid, ihl nl rl hsl q]
    by_cases hq : Key.eq q (Key.of_node (mn nl (BinTree.make_tree nl ll rl))) <;>
      simp_all [Sets_singleton_setoid]

private theorem delete_min_subset (tr : BinTree.t) (hs : bst tr) (q : Key.t) :
    keys (dmin tr) q → keys tr q := by
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _; rw [delete_min_empty]; exact id
  · intro n l _ r _ hs hq
    exact ((delete_min_key_set BinTree Key n l r hs q).mp hq).1

theorem delete_min_Searchtree (tr : BinTree.t) (hs : bst tr) : bst (dmin tr) := by
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _; rw [delete_min_empty]; exact SearchTree.SearchTree_empty BinTree Key
  · intro n l ihl r _ hs
    revert ihl hs
    refine BinTree.t_ind
      (fun l => (bst l → bst (dmin l)) → bst (BinTree.make_tree n l r) → bst (dmin (BinTree.make_tree n l r)))
      ?_ ?_ l
    · intro _ hs
      rw [delete_min_size_1]
      exact ((SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs).2.2.2
    · intro nl ll _ rl _ ih hs
      obtain ⟨hl, hr, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n _ r).mp hs
      rw [delete_min_make_tree, SearchTree.SearchTree_make_tree]
      exact ⟨fun q hq => hl q (delete_min_subset BinTree Key _ hsl q hq), hr, ih hsl, hsr⟩

private theorem swap_head_keys (q : Key.t) (n : Node.t) (l r : BinTree.t)
    (he : Key.eq q (Key.of_node n)) (hs : bst (BinTree.make_tree n l r)) :
    SetEquiv Key (keys (swap q (BinTree.make_tree n l r))) (Union Key (keys l) (keys r)) := by
  revert r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro r _ x
    rw [swap_delete_make_tree_eq_l_empty BinTree Key q n r he]
    simp only [KEY_NOTAIION_SIG.Union, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key x,
      KEY_NOTAIION_SIG.Empty, false_or]
  · intro nl ll _ rl _ r
    revert r
    refine BinTree.t_ind _ ?_ ?_
    · intro _ x
      rw [swap_delete_make_tree_eq_r_empty BinTree Key q n _ he]
      simp only [KEY_NOTAIION_SIG.Union, SearchTree.key_set_empty.{u,v,max v w,k} BinTree Key x,
        KEY_NOTAIION_SIG.Empty, or_false]
    · intro nr lr _ rr _ hs x
      have hsr := ((SearchTree.SearchTree_make_tree BinTree Key n _ _).mp hs).2.2.2
      rw [swap_delete_make_tree_eq BinTree Key q n nl ll rl nr lr rr he]
      have hm : mn n (BinTree.make_tree nr lr rr) = mn nr (BinTree.make_tree nr lr rr) :=
        min_node_same_def BinTree n nr nr lr rr
      rw [hm]
      have hin := min_node_set_in_tree BinTree Key nr nr lr rr x
      simp only [SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key nr lr rr x,
        KEY_NOTAIION_SIG.Union] at hin
      simp only [SearchTree.key_set_make_tree.{u,v,max v w,k} BinTree Key _ _ _ x,
        delete_min_key_set BinTree Key nr lr rr hsr x, KEY_NOTAIION_SIG.Union,
        KEY_NOTAIION_SIG.Intersect]
      by_cases hx : Sets_singleton_setoid Key (Key.of_node (mn nr (BinTree.make_tree nr lr rr))) x <;> simp_all

theorem swap_delete_key_set (n : Key.t) (tr : BinTree.t) (hs : bst tr) :
    SetEquiv Key (keys (swap n tr)) (Intersect Key (fun q => ¬Sets_singleton_setoid Key n q) (keys tr)) :=
  deletion_keys BinTree Key swap (swap_delete_empty BinTree Key) (swap_delete_make_tree_lt BinTree Key)
    (swap_delete_make_tree_gt BinTree Key) (swap_head_keys BinTree Key) n tr hs

theorem swap_delete_SearchTree (tr : BinTree.t) (n : Key.t) (hs : bst tr) : bst (swap n tr) := by
  apply deletion_bst BinTree Key swap (swap_delete_empty BinTree Key) (swap_delete_make_tree_lt BinTree Key)
    (swap_delete_make_tree_gt BinTree Key) (fun q t ht x hx => ((swap_delete_key_set BinTree Key q t ht x).mp hx).2)
    _ tr n hs
  intro q root l r he hs
  revert r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro r hs
    rw [swap_delete_make_tree_eq_l_empty BinTree Key q root r he]
    exact ((SearchTree.SearchTree_make_tree BinTree Key root _ r).mp hs).2.2.2
  · intro nl ll _ rl _ r
    revert r
    refine BinTree.t_ind _ ?_ ?_
    · intro hs
      rw [swap_delete_make_tree_eq_r_empty BinTree Key q root _ he]
      exact ((SearchTree.SearchTree_make_tree BinTree Key root _ _).mp hs).2.2.1
    · intro nr lr _ rr _ hs
      obtain ⟨hl, hr, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key root _ _).mp hs
      rw [swap_delete_make_tree_eq BinTree Key q root nl ll rl nr lr rr he, SearchTree.SearchTree_make_tree]
      refine ⟨?_, min_node_lt BinTree Key root nr lr rr hsr, hsl, delete_min_Searchtree BinTree Key _ hsr⟩
      intro x hx
      have := hl x hx
      have := hr _ (min_node_in_tree BinTree Key root nr lr rr)
      key_order Key

section Values
variable (Value : VALUE_SIG.{u,a} Node)
set_option quotPrecheck false
set_option hygiene false in
local notation "kv" => Abstraction.tree_kv.{u,v,max v w,k,a} BinTree Key Value
set_option hygiene false in
local notation "abs" => Abstraction.Abs.{u,v,max v w,k,a} BinTree Key Value
set_option quotPrecheck true

theorem tree_pre_merge_tree_kv (tr1 tr2 : BinTree.t) (q : Key.t) (val : Value.t) :
    kv tr1 q val ∨ kv tr2 q val ↔ kv (pre tr1 tr2) q val := by
  revert tr2
  revert tr1
  refine BinTree.t_ind _ ?_ ?_
  · intro tr2
    rw [tree_pre_merge_empty, Abstraction.tree_kv_empty_iff]
    simp only [false_or]
  · intro n l _ r ihr tr2
    rw [tree_pre_merge_maketree, Abstraction.tree_kv_make_tree_iff,
      Abstraction.tree_kv_make_tree_iff, ← ihr tr2]
    grind only

theorem pushdown_left_tree_kv (tl tr : BinTree.t) (q : Key.t) (val : Value.t) :
    kv (push tl tr) q val ↔ kv tl q val ∨ kv tr q val := by
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · rw [pushdown_left_empty, Abstraction.tree_kv_empty_iff]
    simp only [or_false]
  · intro n l ihl r _
    rw [pushdown_left_make_tree, Abstraction.tree_kv_make_tree_iff,
      Abstraction.tree_kv_make_tree_iff, ihl]
    grind only

theorem tree_pre_merge_Abs (tr1 tr2 : BinTree.t) (m1 m2 : Key.t → Option Value.t)
    (ho : keys_keys_lt Key (keys tr1) (keys tr2)) (_hs1 : bst tr1) (_hs2 : bst tr2)
    (ha1 : abs tr1 m1) (ha2 : abs tr2 m2) : abs (pre tr1 tr2) (MAP_SIG.merge Key Value m1 m2) := by
  have hm : keys_keys_lt Key (MAP_SIG.domain Key Value m1) (MAP_SIG.domain Key Value m2) := by
    intro x y hx hy
    exact ho x y ((Abstraction.Abs_domain BinTree Key Value tr1 m1 ha1 x).mpr hx)
      ((Abstraction.Abs_domain BinTree Key Value tr2 m2 ha2 y).mpr hy)
  intro q val
  rw [MapFacts.merge_iff Key Value m1 m2 q val hm, ha1 q val, ha2 q val]
  exact tree_pre_merge_tree_kv BinTree Key Value tr1 tr2 q val

private theorem deletion_kv (D : Key.t → BinTree.t → BinTree.t)
    (he : ∀ q, D q BinTree.empty = BinTree.empty)
    (hl : ∀ q n l r, Key.lt q (Key.of_node n) →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n (D q l) r)
    (hr : ∀ q n l r, Key.lt (Key.of_node n) q →
      D q (BinTree.make_tree n l r) = BinTree.make_tree n l (D q r))
    (hh : ∀ q n l r, Key.eq q (Key.of_node n) → bst (BinTree.make_tree n l r) →
      ∀ x val, kv (D q (BinTree.make_tree n l r)) x val ↔ kv l x val ∨ kv r x val)
    (q : Key.t) (tr : BinTree.t) (hs : bst tr) (x : Key.t) (val : Value.t) :
    kv (D q tr) x val ↔ ¬Key.eq x q ∧ kv tr x val := by
  revert tr
  refine BinTree.t_ind _ ?_ ?_
  · intro _
    rw [he]
    simp only [Abstraction.tree_kv_empty_iff, and_false]
  · intro n l ihl r ihr hs
    obtain ⟨hleft, hright, hsl, hsr⟩ := (SearchTree.SearchTree_make_tree BinTree Key n l r).mp hs
    rcases Key.lt_total q (Key.of_node n) with hlt | heq | hgt
    · rw [hl q n l r hlt, Abstraction.tree_kv_make_tree_iff,
        Abstraction.tree_kv_make_tree_iff, ihl hsl]
      have hroot : Key.eq x (Key.of_node n) → ¬Key.eq x q := by
        intro hx hq; key_order Key
      have hright' : kv r x val → ¬Key.eq x q := by
        intro hx hq
        have := hright x (Abstraction.tree_kv_key_set BinTree Key Value r x val hx)
        key_order Key
      by_cases hx : Key.eq x q <;> simp_all
    · rw [hh q n l r heq hs x val, Abstraction.tree_kv_make_tree_iff]
      have hroot : Key.eq x (Key.of_node n) ↔ Key.eq x q := by
        constructor <;> intro hx <;> key_order Key
      have hleft' : kv l x val → ¬Key.eq x q := by
        intro hx hq
        have := hleft x (Abstraction.tree_kv_key_set BinTree Key Value l x val hx)
        key_order Key
      have hright' : kv r x val → ¬Key.eq x q := by
        intro hx hq
        have := hright x (Abstraction.tree_kv_key_set BinTree Key Value r x val hx)
        key_order Key
      by_cases hx : Key.eq x q <;> simp_all
    · rw [hr q n l r hgt, Abstraction.tree_kv_make_tree_iff,
        Abstraction.tree_kv_make_tree_iff, ihr hsr]
      have hroot : Key.eq x (Key.of_node n) → ¬Key.eq x q := by
        intro hx hq; key_order Key
      have hleft' : kv l x val → ¬Key.eq x q := by
        intro hx hq
        have := hleft x (Abstraction.tree_kv_key_set BinTree Key Value l x val hx)
        key_order Key
      by_cases hx : Key.eq x q <;> simp_all

theorem delete_Abs (tr : BinTree.t) (m : Key.t → Option Value.t) (n : Key.t)
    (hs : bst tr) (ha : abs tr m) : abs (del n tr) (MAP_SIG.delete Key Value n m) := by
  intro q val
  rw [MapFacts.delete_iff, ha q val]
  symm
  apply deletion_kv BinTree Key Value del (delete_empty BinTree Key) (delete_make_tree_lt BinTree Key)
    (delete_make_tree_gt BinTree Key) _ n tr hs q val
  intro q root l r he _ x val
  rw [delete_make_tree_eq BinTree Key q root l r he]
  exact (tree_pre_merge_tree_kv BinTree Key Value l r x val).symm

theorem pushdown_delete_Abs (tr : BinTree.t) (m : Key.t → Option Value.t) (n : Key.t)
    (hs : bst tr) (ha : abs tr m) : abs (pdel n tr) (MAP_SIG.delete Key Value n m) := by
  intro q val
  rw [MapFacts.delete_iff, ha q val]
  symm
  apply deletion_kv BinTree Key Value pdel (pushdown_delete_empty BinTree Key) (pushdown_delete_make_tree_lt BinTree Key)
    (pushdown_delete_make_tree_gt BinTree Key) _ n tr hs q val
  intro q root l r he _ x val
  rw [pushdown_delete_make_tree_eq BinTree Key q root l r he]
  exact pushdown_left_tree_kv BinTree Key Value l r x val

theorem delete_min_tree_kv (n : Node.t) (l r : BinTree.t) (q : Key.t) (val : Value.t) :
    kv (BinTree.make_tree n l r) q val ↔
      (Key.eq q (Key.of_node (mn n (BinTree.make_tree n l r))) ∧
        val = Value.of_node (mn n (BinTree.make_tree n l r))) ∨
      kv (dmin (BinTree.make_tree n l r)) q val := by
  revert n r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro n r
    rw [delete_min_size_1, min_node_size_1, Abstraction.tree_kv_make_tree_iff,
      Abstraction.tree_kv_empty_iff]
    simp only [false_or]
  · intro nl ll ihl rl _ n r
    rw [delete_min_make_tree, min_node_make_tree, min_node_same_def BinTree n nl nl ll rl]
    rw [Abstraction.tree_kv_make_tree_iff BinTree Key Value n (BinTree.make_tree nl ll rl) r,
      Abstraction.tree_kv_make_tree_iff BinTree Key Value n (dmin (BinTree.make_tree nl ll rl)) r,
      ihl nl rl]
    grind only

theorem swap_delete_Abs (tr : BinTree.t) (m : Key.t → Option Value.t) (n : Key.t)
    (hs : bst tr) (ha : abs tr m) : abs (swap n tr) (MAP_SIG.delete Key Value n m) := by
  intro q val
  rw [MapFacts.delete_iff, ha q val]
  symm
  apply deletion_kv BinTree Key Value swap (swap_delete_empty BinTree Key) (swap_delete_make_tree_lt BinTree Key)
    (swap_delete_make_tree_gt BinTree Key) _ n tr hs q val
  intro q root l r he hs x val
  clear hs
  revert r
  revert l
  refine BinTree.t_ind _ ?_ ?_
  · intro r
    rw [swap_delete_make_tree_eq_l_empty BinTree Key q root r he, Abstraction.tree_kv_empty_iff]
    simp only [false_or]
  · intro nl ll _ rl _ r
    revert r
    refine BinTree.t_ind _ ?_ ?_
    · rw [swap_delete_make_tree_eq_r_empty BinTree Key q root _ he, Abstraction.tree_kv_empty_iff]
      simp only [or_false]
    · intro nr lr _ rr _
      rw [swap_delete_make_tree_eq BinTree Key q root nl ll rl nr lr rr he,
        Abstraction.tree_kv_make_tree_iff,
        min_node_same_def BinTree root nr nr lr rr,
        delete_min_tree_kv BinTree Key Value nr lr rr x val]

end Values
end Semantics

end AUXLib.BinaryTree.BinTreeDelete
