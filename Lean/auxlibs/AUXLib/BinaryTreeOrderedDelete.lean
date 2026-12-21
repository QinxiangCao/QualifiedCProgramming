import AUXLib.BinaryTreeOrderedInsert

/-! Correctness of the existing right-spine pre-merge deletion algorithm.
This specialization uses native equality in the original BinaryTree definitions;
the ordering laws are explicit, and impose no representation on keys or values. -/
namespace AUXLib.BinaryTree.OrderedFacts

universe u v
local instance nativeEqDeleteSetoid {Key : Type u} [DecidableEq Key] :
    DecidableSetoid Key := DecidableSetoid.ofEq Key

variable {Key : Type u} {Value : Type v}
variable [LT Key] [DecidableEq Key] [DecidableLT Key]

omit [LT Key] [DecidableLT Key] in
theorem tree_pre_merge_key_set (tl tr : Tree Key Value) (q : Key) :
    key_set (tree_pre_merge tl tr) q ↔ key_set tl q ∨ key_set tr q := by
  induction tl with
  | empty => simp [tree_pre_merge, key_set, empty_set]
  | make_tree l k v r ihl ihr =>
      simp only [tree_pre_merge, key_set, set_union, Sets_singleton_setoid, ihr]
      constructor
      · rintro (hl | hk | hr | htr)
        · exact Or.inl (Or.inl hl)
        · exact Or.inl (Or.inr (Or.inl hk))
        · exact Or.inl (Or.inr (Or.inr hr))
        · exact Or.inr htr
      · rintro ((hl | hk | hr) | htr)
        · exact Or.inl hl
        · exact Or.inr (Or.inl hk)
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inr (Or.inr htr))

omit [DecidableLT Key] in
theorem tree_pre_merge_SearchTree (tl tr : Tree Key Value)
    (hall : keys_keys_lt (key_set tl) (key_set tr))
    (hstl : SearchTree tl) (hstr : SearchTree tr) :
    SearchTree (tree_pre_merge tl tr) := by
  induction tl with
  | empty => simpa [tree_pre_merge] using hstr
  | make_tree l k v r ihl ihr =>
      rcases hstl with ⟨hlk, hkr, hsl, hsr⟩
      simp only [tree_pre_merge, SearchTree]
      refine ⟨hlk, ?_, hsl, ?_⟩
      · intro q hq
        rw [tree_pre_merge_key_set] at hq
        rcases hq with hq | hq
        · exact hkr q hq
        · exact hall k q (Or.inr (Or.inl rfl)) hq
      · apply ihr
        · intro a b ha hb
          exact hall a b (Or.inr (Or.inr ha)) hb
        · exact hsr

variable (hirr : ∀ x : Key, ¬ x < x)
variable (htrans : ∀ {x y z : Key}, x < y → y < z → x < z)
variable (htotal : ∀ x y : Key, x < y ∨ x = y ∨ y < x)
include hirr htrans htotal

theorem delete_tree_kv (tr : Tree Key Value) (k : Key)
    (hst : SearchTree tr) (q : Key) (w : Value) :
    tree_kv (delete k tr) q w ↔ q ≠ k ∧ tree_kv tr q w := by
  induction tr with
  | empty => simp [delete, tree_kv]
  | make_tree l k0 v0 r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      rcases htotal k k0 with h | h | h
      · have hroot_ne : q = k0 → q ≠ k := by
          intro hq heq
          subst q
          subst k0
          exact hirr k h
        have hr_ne : tree_kv r q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (htrans h (hkr k (tree_kv_key_set hkv)))
        simp only [delete, h, if_pos, tree_kv, setoidEq_iff]
        rw [ihl hsl]
        constructor
        · rintro (⟨hne, hl⟩ | hroot | hr)
          · exact ⟨hne, Or.inl hl⟩
          · exact ⟨hroot_ne hroot.1, Or.inr (Or.inl hroot)⟩
          · exact ⟨hr_ne hr, Or.inr (Or.inr hr)⟩
        · rintro ⟨hne, hl | hroot | hr⟩
          · exact Or.inl ⟨hne, hl⟩
          · exact Or.inr (Or.inl hroot)
          · exact Or.inr (Or.inr hr)
      · subst k0
        have hl_ne : tree_kv l q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (hlk k (tree_kv_key_set hkv))
        have hr_ne : tree_kv r q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (hkr k (tree_kv_key_set hkv))
        simp only [delete, hirr, if_false, setoidEq_iff, if_pos]
        rw [← tree_pre_merge_tree_kv]
        constructor
        · rintro (hl | hr)
          · exact ⟨hl_ne hl, Or.inl hl⟩
          · exact ⟨hr_ne hr, Or.inr (Or.inr hr)⟩
        · rintro ⟨hne, hl | hroot | hr⟩
          · exact Or.inl hl
          · exact (hne hroot.1).elim
          · exact Or.inr hr
      · have hnlt : ¬ k < k0 := fun h' => hirr k (htrans h' h)
        have hne0 : k ≠ k0 := by
          intro heq
          subst k0
          exact hirr k h
        have hl_ne : tree_kv l q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (htrans (hlk k (tree_kv_key_set hkv)) h)
        have hroot_ne : q = k0 → q ≠ k := by
          intro hq heq
          exact hne0 (heq.symm.trans hq)
        simp only [delete, hnlt, setoidEq_iff, hne0, if_false, tree_kv]
        rw [ihr hsr]
        constructor
        · rintro (hl | hroot | ⟨hne, hr⟩)
          · exact ⟨hl_ne hl, Or.inl hl⟩
          · exact ⟨hroot_ne hroot.1, Or.inr (Or.inl hroot)⟩
          · exact ⟨hne, Or.inr (Or.inr hr)⟩
        · rintro ⟨hne, hl | hroot | hr⟩
          · exact Or.inl hl
          · exact Or.inr (Or.inl hroot)
          · exact Or.inr (Or.inr ⟨hne, hr⟩)

theorem delete_key_set (tr : Tree Key Value) (k : Key) (hst : SearchTree tr)
    (q : Key) : key_set (delete k tr) q ↔ q ≠ k ∧ key_set tr q := by
  constructor
  · intro hq
    rcases key_set_tree_kv_exists.mp hq with ⟨w, hkv⟩
    rw [delete_tree_kv hirr htrans htotal tr k hst q w] at hkv
    exact ⟨hkv.1, tree_kv_key_set hkv.2⟩
  · rintro ⟨hne, hq⟩
    rcases key_set_tree_kv_exists.mp hq with ⟨w, hkv⟩
    apply key_set_tree_kv_exists.mpr
    exact ⟨w, (delete_tree_kv hirr htrans htotal tr k hst q w).mpr ⟨hne, hkv⟩⟩

theorem delete_SearchTree (tr : Tree Key Value) (k : Key)
    (hst : SearchTree tr) : SearchTree (delete k tr) := by
  induction tr with
  | empty => simpa [delete] using (SearchTree_empty (Key := Key) (Value := Value))
  | make_tree l k0 v0 r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      rcases htotal k k0 with h | h | h
      · simp only [delete, h, if_pos, SearchTree, setoidEq_iff]
        refine ⟨?_, hkr, ihl hsl, hsr⟩
        intro q hq
        rw [delete_key_set hirr htrans htotal l k hsl] at hq
        exact hlk q hq.2
      · subst k0
        simp only [delete, hirr, if_false, setoidEq_iff, if_pos]
        apply tree_pre_merge_SearchTree l r
        · intro a b ha hb
          exact htrans (hlk a ha) (hkr b hb)
        · exact hsl
        · exact hsr
      · have hnlt : ¬ k < k0 := fun h' => hirr k (htrans h' h)
        have hne : k ≠ k0 := by
          intro heq
          subst k0
          exact hirr k h
        simp only [delete, hnlt, setoidEq_iff, hne, if_false, SearchTree]
        refine ⟨hlk, ?_, hsl, ihr hsr⟩
        intro q hq
        rw [delete_key_set hirr htrans htotal r k hsr] at hq
        exact hkr q hq.2

theorem delete_Abs (tr : Tree Key Value) (m : Mapping Key Value)
    (k : Key) (hst : SearchTree tr) (habs : Abs tr m) :
    Abs (delete k tr) (Map.delete k m) := by
  intro q w
  rw [Map.delete_iff, habs, delete_tree_kv hirr htrans htotal tr k hst q w]
  simp only [setoidNe, setoidEq_iff]

end AUXLib.BinaryTree.OrderedFacts
