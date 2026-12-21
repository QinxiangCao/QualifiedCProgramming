import AUXLib.BinaryTreePaths
import AUXLib.BinaryTreeOrderedInsert

/-! Correctness of the predecessor-extraction deletion algorithm.
Native key equality is fixed locally to agree with BstKeyValueSig. Keys and
payloads are otherwise arbitrary. The ordering laws are explicit proof inputs;
no address layout, C environment, integer representation or memory predicate is
part of this mathematical layer. -/

namespace AUXLib.BinaryTree.Paths.PredecessorFacts

universe u v

variable {Key : Type u} {Value : Type v}
variable [DecidableEq Key]
local instance : DecidableSetoid Key := DecidableSetoid.ofEq Key
open Tree (make_tree)

theorem find_pre_tree_kv_split (tl : Tree Key Value) (k : Key) (v : Value) (tr : Tree Key Value)
    (q : Key) (w : Value) :
    let res := find_pre tl k v tr
    tree_kv (make_tree tl k v tr) q w <->
      tree_kv (combine_tree res.pt res.l_tree) q w ∨
        (q = res.k /\ w = res.v) := by
  induction tr generalizing tl k v with
  | empty =>
      simp only [find_pre, combine_tree]
      change
        AUXLib.BinaryTree.tree_kv (.make_tree tl k v .empty) q w <->
          AUXLib.BinaryTree.tree_kv tl q w \/ (q = k /\ w = v)
      rw [tree_kv_make_tree_iff, tree_kv_empty_iff]
      simp only [AUXLib.BinaryTree.OrderedFacts.setoidEq_iff, or_false]
  | make_tree a y z b iha ihb =>
      simp only [find_pre]
      let res := find_pre a y z b
      change tree_kv (make_tree tl k v (.make_tree a y z b)) q w <->
        tree_kv (combine_tree (res.pt ++ [RH k v tl]) res.l_tree) q w ∨
          (q = res.k /\ w = res.v)
      rw [combine_tree_make_tree]
      change
        (tree_kv tl q w \/ (q = k /\ w = v) \/
          tree_kv (.make_tree a y z b) q w) <->
        (tree_kv tl q w \/ (q = k /\ w = v) \/
          tree_kv (combine_tree res.pt res.l_tree) q w) \/
          (q = res.k /\ w = res.v)
      have hinner :
          tree_kv (.make_tree a y z b) q w <->
            tree_kv (combine_tree res.pt res.l_tree) q w ∨
              (q = res.k /\ w = res.v) := by
        simpa only [res] using (ihb a y z)
      rw [hinner]
      constructor
      · rintro (ha | hb | hc | hd)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr (Or.inl hb))
        · exact Or.inl (Or.inr (Or.inr hc))
        · exact Or.inr hd
      · rintro (habc | hd)
        · rcases habc with ha | hb | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr (Or.inl hc))
        · exact Or.inr (Or.inr (Or.inr hd))

theorem find_pre_key_mem (tl : Tree Key Value) (k : Key) (v : Value) (tr : Tree Key Value) :
    let res := find_pre tl k v tr
    tree_kv (make_tree tl k v tr) res.k res.v := by
  dsimp only
  apply (find_pre_tree_kv_split tl k v tr _ _).2
  exact Or.inr ⟨rfl, rfl⟩

theorem find_pre_remaining_key_subset (tl : Tree Key Value) (k : Key) (v : Value)
    (tr : Tree Key Value) (q : Key) :
    let res := find_pre tl k v tr
    key_set (combine_tree res.pt res.l_tree) q ->
      key_set (make_tree tl k v tr) q := by
  dsimp only
  intro hq
  rcases key_set_tree_kv_exists.mp hq with ⟨w, hkv⟩
  apply key_set_tree_kv_exists.mpr
  exact ⟨w, (find_pre_tree_kv_split tl k v tr q w).2 (Or.inl hkv)⟩

variable [LT Key]

theorem find_pre_remaining_SearchTree (tl : Tree Key Value) (k : Key) (v : Value)
    (tr : Tree Key Value) (hst : SearchTree (make_tree tl k v tr)) :
    let res := find_pre tl k v tr
    SearchTree (combine_tree res.pt res.l_tree) := by
  induction tr generalizing tl k v with
  | empty =>
      exact hst.2.2.1
  | make_tree a y z b iha ihb =>
      simp only [find_pre]
      let res := find_pre a y z b
      rw [combine_tree_make_tree]
      rcases hst with ⟨hlt, hkr, hsl, hsr⟩
      change SearchTree (make_tree tl k v (combine_tree res.pt res.l_tree))
      refine ⟨hlt, ?_, hsl, ihb a y z hsr⟩
      intro q hq
      exact hkr q (find_pre_remaining_key_subset a y z b q hq)

variable (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
include htrans

theorem find_pre_remaining_lt_key (tl : Tree Key Value) (k : Key) (v : Value)
    (tr : Tree Key Value) (hst : SearchTree (make_tree tl k v tr)) :
    let res := find_pre tl k v tr
    keys_key_lt (key_set (combine_tree res.pt res.l_tree)) res.k := by
  induction tr generalizing tl k v with
  | empty =>
      exact hst.1
  | make_tree a y z b iha ihb =>
      simp only [find_pre]
      let res := find_pre a y z b
      rw [combine_tree_make_tree]
      rcases hst with ⟨hlt, hkr, hsl, hsr⟩
      have hresRight : key_set (.make_tree a y z b) res.k :=
        tree_kv_key_set (find_pre_key_mem a y z b)
      have hkres : k < res.k := hkr res.k hresRight
      have hinner := ihb a y z hsr
      intro q hq
      rcases hq with hq | hq | hq
      · exact htrans (hlt q hq) hkres
      · subst q
        exact hkres
      · exact hinner q hq

variable [DecidableLT Key]
variable (hirr : ∀ x : Key, ¬ x < x)
variable (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x)
include hirr htotal

theorem tree_delete'_tree_kv (tr : Tree Key Value) (x q : Key) (w : Value)
    (hst : SearchTree tr) :
    tree_kv (tree_delete' x tr) q w <-> q ≠ x /\ tree_kv tr q w := by
  induction tr with
  | empty =>
      rw [tree_delete'.eq_def]
      dsimp only
      change
        AUXLib.BinaryTree.tree_kv (.empty : Tree Key Value) q w <->
          q ≠ x /\ AUXLib.BinaryTree.tree_kv .empty q w
      rw [tree_kv_empty_iff]
      simp
  | make_tree l k v r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      by_cases hlt : x < k
      · rw [tree_delete'.eq_def]
        dsimp only
        simp only [hlt, if_pos]
        change
          (tree_kv (tree_delete' x l) q w ∨ (q = k /\ w = v) ∨
            tree_kv r q w) <->
          q ≠ x /\ (tree_kv l q w ∨ (q = k /\ w = v) ∨ tree_kv r q w)
        rw [ihl hsl]
        constructor
        · rintro (⟨hne, hl⟩ | hroot | hr)
          · exact ⟨hne, Or.inl hl⟩
          · rcases hroot with ⟨hq, hw⟩
            subst q
            refine ⟨?_, Or.inr (Or.inl ⟨rfl, hw⟩)⟩
            intro hkx
            subst x
            exact (hirr k hlt).elim
          · have hkq := hkr q (tree_kv_key_set hr)
            refine ⟨?_, Or.inr (Or.inr hr)⟩
            intro hqx
            subst q
            exact (hirr x (htrans hlt hkq)).elim
        · rintro ⟨hne, hl | hroot | hr⟩
          · exact Or.inl ⟨hne, hl⟩
          · exact Or.inr (Or.inl hroot)
          · exact Or.inr (Or.inr hr)
      · by_cases heq : x = k
        · subst x
          cases l with
          | empty =>
              rw [tree_delete'.eq_def]
              dsimp only
              simp only [hirr, if_false, if_pos]
              change BinaryTree.tree_kv r q w <-> q ≠ k /\
                BinaryTree.tree_kv (.make_tree .empty k v r) q w
              rw [tree_kv_make_tree_iff]
              simp only [tree_kv_empty_iff, false_or]
              constructor
              · intro hr
                have hkq := hkr q (tree_kv_key_set hr)
                refine ⟨?_, Or.inr hr⟩
                intro hqk
                subst q
                exact (hirr k hkq).elim
              · rintro ⟨hne, hroot | hr⟩
                · exact (hne hroot.1).elim
                · exact hr
          | make_tree ll lk lv lr =>
              let res := find_pre ll lk lv lr
              rw [tree_delete'.eq_def]
              dsimp only
              simp only [hirr, if_false, if_pos]
              change
                (tree_kv (combine_tree res.pt res.l_tree) q w ∨
                  (q = res.k /\ w = res.v) ∨ tree_kv r q w) <->
                q ≠ k /\
                  (tree_kv (.make_tree ll lk lv lr) q w ∨
                    (q = k /\ w = v) ∨ tree_kv r q w)
              have hsplit := find_pre_tree_kv_split ll lk lv lr q w
              have hleft :
                  tree_kv (.make_tree ll lk lv lr) q w <->
                    tree_kv (combine_tree res.pt res.l_tree) q w ∨
                      (q = res.k /\ w = res.v) := by
                simpa only [res] using hsplit
              constructor
              · rintro (hrem | hpre | hr)
                · have hold := hleft.mpr (Or.inl hrem)
                  have hqk := hlk q (tree_kv_key_set hold)
                  refine ⟨?_, Or.inl hold⟩
                  intro heq
                  subst q
                  exact (hirr k hqk).elim
                · have hold := hleft.mpr (Or.inr hpre)
                  have hqk := hlk q (tree_kv_key_set hold)
                  refine ⟨?_, Or.inl hold⟩
                  intro heq
                  subst q
                  exact (hirr k hqk).elim
                · have hkq := hkr q (tree_kv_key_set hr)
                  refine ⟨?_, Or.inr (Or.inr hr)⟩
                  intro heq
                  subst q
                  exact (hirr k hkq).elim
              · rintro ⟨hne, hleftOld | hroot | hr⟩
                · rcases hleft.mp hleftOld with hrem | hpre
                  · exact Or.inl hrem
                  · exact Or.inr (Or.inl hpre)
                · exact (hne hroot.1).elim
                · exact Or.inr (Or.inr hr)
        · have hkx : k < x := by
            rcases htotal x k with hxk | hxk | hkx
            · exact (hlt hxk).elim
            · exact (heq hxk).elim
            · exact hkx
          rw [tree_delete'.eq_def]
          dsimp only
          simp only [hlt, heq, if_false]
          change
            (tree_kv l q w ∨ (q = k /\ w = v) ∨
              tree_kv (tree_delete' x r) q w) <->
            q ≠ x /\ (tree_kv l q w ∨ (q = k /\ w = v) ∨ tree_kv r q w)
          rw [ihr hsr]
          constructor
          · rintro (hl | hroot | ⟨hne, hr⟩)
            · have hqk := hlk q (tree_kv_key_set hl)
              refine ⟨?_, Or.inl hl⟩
              intro hqx
              subst q
              exact (hirr x (htrans hqk hkx)).elim
            · rcases hroot with ⟨hq, hw⟩
              subst q
              refine ⟨?_, Or.inr (Or.inl ⟨rfl, hw⟩)⟩
              intro hk
              subst x
              exact (hirr k hkx).elim
            · exact ⟨hne, Or.inr (Or.inr hr)⟩
          · rintro ⟨hne, hl | hroot | hr⟩
            · exact Or.inl hl
            · exact Or.inr (Or.inl hroot)
            · exact Or.inr (Or.inr ⟨hne, hr⟩)

theorem tree_delete'_key_set (tr : Tree Key Value) (x q : Key)
    (hst : SearchTree tr) :
    key_set (tree_delete' x tr) q <-> q ≠ x /\ key_set tr q := by
  constructor
  · intro hq
    rcases key_set_tree_kv_exists.mp hq with ⟨w, hkv⟩
    have h := (tree_delete'_tree_kv htrans hirr htotal tr x q w hst).mp hkv
    exact ⟨h.1, tree_kv_key_set h.2⟩
  · rintro ⟨hne, hq⟩
    rcases key_set_tree_kv_exists.mp hq with ⟨w, hkv⟩
    apply key_set_tree_kv_exists.mpr
    exact ⟨w, (tree_delete'_tree_kv htrans hirr htotal tr x q w hst).mpr ⟨hne, hkv⟩⟩

theorem delete'_SearchTree (tr : Tree Key Value) (x : Key) (hst : SearchTree tr) :
    SearchTree (tree_delete' x tr) := by
  induction tr with
  | empty => exact hst
  | make_tree l k v r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      by_cases hlt : x < k
      · rw [tree_delete'.eq_def]
        dsimp only
        simp only [hlt, if_pos]
        change SearchTree (.make_tree (tree_delete' x l) k v r)
        refine ⟨?_, hkr, ihl hsl, hsr⟩
        intro q hq
        exact hlk q ((tree_delete'_key_set htrans hirr htotal l x q hsl).mp hq).2
      · by_cases heq : x = k
        · subst x
          cases l with
          | empty =>
              rw [tree_delete'_make_tree_eq_empty k k v r (hirr k) rfl]
              exact hsr
          | make_tree ll lk lv lr =>
              let res := find_pre ll lk lv lr
              rw [tree_delete'.eq_def]
              dsimp only
              simp only [hirr, if_false, if_pos]
              change SearchTree
                (.make_tree (combine_tree res.pt res.l_tree) res.k res.v r)
              have hleft : SearchTree (.make_tree ll lk lv lr) := hsl
              have hresMem : key_set (.make_tree ll lk lv lr) res.k :=
                tree_kv_key_set (find_pre_key_mem ll lk lv lr)
              have hresRoot : res.k < k := hlk res.k hresMem
              refine ⟨find_pre_remaining_lt_key htrans ll lk lv lr hleft, ?_,
                find_pre_remaining_SearchTree ll lk lv lr hleft, hsr⟩
              intro q hq
              exact htrans hresRoot (hkr q hq)
        · have hkx : k < x := by
            rcases htotal x k with hxk | hxk | hkx
            · exact (hlt hxk).elim
            · exact (heq hxk).elim
            · exact hkx
          rw [tree_delete'.eq_def]
          dsimp only
          simp only [hlt, heq, if_false]
          change SearchTree (.make_tree l k v (tree_delete' x r))
          refine ⟨hlk, ?_, hsl, ihr hsr⟩
          intro q hq
          exact hkr q ((tree_delete'_key_set htrans hirr htotal r x q hsr).mp hq).2

theorem delete'_Abs (tr : Tree Key Value) (m : Mapping Key Value) (x : Key)
    (hst : SearchTree tr) (habs : Abs tr m) :
    Abs (tree_delete' x tr) (Map.delete x m) := by
  intro q w
  rw [AUXLib.BinaryTree.Map.delete_iff, habs]
  exact (tree_delete'_tree_kv htrans hirr htotal tr x q w hst).symm


end AUXLib.BinaryTree.Paths.PredecessorFacts
