import AUXLib.BinaryTree

namespace AUXLib.BinaryTree.OrderedFacts

universe u v

-- BstKeyValueSig uses native equality. Fix only that equality adapter locally;
-- no global instance changes the setoid behavior of the existing tree library.
local instance nativeEqSetoid {Key : Type u} [DecidableEq Key] : DecidableSetoid Key :=
  DecidableSetoid.ofEq Key

variable {Key : Type u} {Value : Type v}

theorem setoidEq_iff [DecidableEq Key] (a b : Key) : setoidEq a b ↔ a = b := Iff.rfl
theorem setoidNe_iff [DecidableEq Key] (a b : Key) : setoidNe a b ↔ a ≠ b := Iff.rfl

attribute [local simp] setoidEq_iff setoidNe_iff

theorem order_asymm [LT Key] (hirr : ∀ a : Key, ¬ a < a)
    (htrans : ∀ {a b c : Key}, a < b → b < c → a < c)
    {a b : Key} (hab : a < b) : ¬ b < a :=
  fun hba => hirr a (htrans hab hba)

theorem order_ne [LT Key] (hirr : ∀ a : Key, ¬ a < a)
    {a b : Key} (hab : a < b) : a ≠ b := by
  intro heq
  subst b
  exact hirr a hab

variable [LT Key] [DecidableEq Key] [DecidableLT Key]

theorem insert_key_set (k : Key) (v : Value) (tr : Tree Key Value) (q : Key) :
    key_set (insert k v tr) q ↔ q = k ∨ key_set tr q := by
  induction tr with
  | empty =>
      simp [insert, key_set, set_union, Sets_singleton_setoid, empty_set]
  | make_tree l k0 v0 r ihl ihr =>
      by_cases hlt : k < k0
      · simp [insert, key_set, set_union, Sets_singleton_setoid, hlt, ihl,
          or_assoc, or_left_comm]
      · by_cases heq : k = k0
        · subst k0
          simp [insert, key_set, set_union, Sets_singleton_setoid, hlt, or_left_comm]
        · simp [insert, key_set, set_union, Sets_singleton_setoid, hlt, heq, ihr,
            or_left_comm]

theorem insert_SearchTree
    (hirr : ∀ a : Key, ¬ a < a)
    (htrans : ∀ {a b c : Key}, a < b → b < c → a < c)
    (htotal : ∀ a b : Key, a < b ∨ a = b ∨ b < a)
    (tr : Tree Key Value) (k : Key) (v : Value) (hst : SearchTree tr) :
    SearchTree (insert k v tr) := by
  induction tr with
  | empty => simp [insert, SearchTree, keys_key_lt, key_keys_lt, key_set, empty_set]
  | make_tree l k0 v0 r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      rcases htotal k k0 with h | h | h
      · simp only [insert, h, if_pos, SearchTree, setoidEq_iff]
        refine ⟨?_, hkr, ihl hsl, hsr⟩
        intro q hq
        rw [insert_key_set] at hq
        rcases hq with rfl | hq
        · exact h
        · exact hlk q hq
      · subst k0
        simp [insert, hirr k, SearchTree, hlk, hkr, hsl, hsr]
      · have hnlt : ¬ k < k0 := order_asymm hirr htrans h
        have hne : k ≠ k0 := (order_ne hirr h).symm
        simp only [insert, hnlt, hne, if_false, SearchTree, setoidEq_iff]
        refine ⟨hlk, ?_, hsl, ihr hsr⟩
        intro q hq
        rw [insert_key_set] at hq
        rcases hq with rfl | hq
        · exact h
        · exact hkr q hq

theorem insert_tree_kv
    (hirr : ∀ a : Key, ¬ a < a)
    (htrans : ∀ {a b c : Key}, a < b → b < c → a < c)
    (htotal : ∀ a b : Key, a < b ∨ a = b ∨ b < a)
    (tr : Tree Key Value) (k : Key) (v : Value) (hst : SearchTree tr) (q : Key) (w : Value) :
    tree_kv (insert k v tr) q w ↔
      (q = k ∧ w = v) ∨ (q ≠ k ∧ tree_kv tr q w) := by
  induction tr with
  | empty => simp [insert, tree_kv]
  | make_tree l k0 v0 r ihl ihr =>
      rcases hst with ⟨hlk, hkr, hsl, hsr⟩
      rcases htotal k k0 with h | h | h
      · have hk0 : k ≠ k0 := order_ne hirr h
        have hr_ne : tree_kv r q w → q ≠ k := by
          intro hkv heq
          subst q
          exact order_asymm hirr htrans h (hkr k (tree_kv_key_set hkv))
        simp only [insert, h, if_pos, tree_kv, setoidEq_iff]
        rw [ihl hsl]
        constructor <;> intro hgoal
        · rcases hgoal with hnew | hold | hr
          · exact hnew.elim Or.inl (fun hx => Or.inr ⟨hx.1, Or.inl hx.2⟩)
          · exact Or.inr ⟨fun hqk => hk0 (hqk.symm.trans hold.1), Or.inr (Or.inl hold)⟩
          · exact Or.inr ⟨hr_ne hr, Or.inr (Or.inr hr)⟩
        · rcases hgoal with hnew | ⟨hne, hold⟩
          · exact Or.inl (Or.inl hnew)
          · rcases hold with hl | hroot | hr
            · exact Or.inl (Or.inr ⟨hne, hl⟩)
            · exact Or.inr (Or.inl hroot)
            · exact Or.inr (Or.inr hr)
      · subst k0
        simp only [insert, hirr k, if_false, if_pos, tree_kv, setoidEq_iff]
        have hl_ne : tree_kv l q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (hlk k (tree_kv_key_set hkv))
        have hr_ne : tree_kv r q w → q ≠ k := by
          intro hkv heq
          subst q
          exact hirr k (hkr k (tree_kv_key_set hkv))
        constructor <;> intro hgoal
        · rcases hgoal with hl | hroot | hr
          · exact Or.inr ⟨hl_ne hl, Or.inl hl⟩
          · exact Or.inl hroot
          · exact Or.inr ⟨hr_ne hr, Or.inr (Or.inr hr)⟩
        · rcases hgoal with hroot | ⟨hne, hold⟩
          · exact Or.inr (Or.inl hroot)
          · rcases hold with hl | hroot | hr
            · exact Or.inl hl
            · exact (hne hroot.1).elim
            · exact Or.inr (Or.inr hr)
      · have hnlt : ¬ k < k0 := order_asymm hirr htrans h
        have hne0 : k ≠ k0 := (order_ne hirr h).symm
        have hl_ne : tree_kv l q w → q ≠ k := by
          intro hkv heq
          subst q
          exact order_asymm hirr htrans h (hlk k (tree_kv_key_set hkv))
        simp only [insert, hnlt, hne0, if_false, tree_kv, setoidEq_iff]
        rw [ihr hsr]
        constructor <;> intro hgoal
        · rcases hgoal with hl | hroot | hnew
          · exact Or.inr ⟨hl_ne hl, Or.inl hl⟩
          · exact Or.inr ⟨fun hqk => hne0 (hqk.symm.trans hroot.1), Or.inr (Or.inl hroot)⟩
          · exact hnew.elim Or.inl (fun hx => Or.inr ⟨hx.1, Or.inr (Or.inr hx.2)⟩)
        · rcases hgoal with hnew | ⟨hne, hold⟩
          · exact Or.inr (Or.inr (Or.inl hnew))
          · rcases hold with hl | hroot | hr
            · exact Or.inl hl
            · exact Or.inr (Or.inl hroot)
            · exact Or.inr (Or.inr (Or.inr ⟨hne, hr⟩))

theorem insert_Abs
    (hirr : ∀ a : Key, ¬ a < a)
    (htrans : ∀ {a b c : Key}, a < b → b < c → a < c)
    (htotal : ∀ a b : Key, a < b ∨ a = b ∨ b < a)
    (tr : Tree Key Value) (m : Mapping Key Value) (k : Key) (v : Value)
    (hst : SearchTree tr) (habs : Abs tr m) :
    Abs (insert k v tr) (Map.insert k v m) := by
  intro q w
  rw [Map.insert_iff, habs, insert_tree_kv hirr htrans htotal tr k v hst q w]
  simp only [setoidEq_iff, setoidNe_iff]

end AUXLib.BinaryTree.OrderedFacts
