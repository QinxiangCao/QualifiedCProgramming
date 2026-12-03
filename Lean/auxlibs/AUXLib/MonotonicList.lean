import AUXLib.ListLib

namespace AUXLib

def mono_inc (l : List Int) : Prop :=
  ∀ i j, 0 ≤ i → i < j → j < Zlength l → Znth i l 0 < Znth j l 0

def mono_nondec (l : List Int) : Prop :=
  ∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → Znth i l 0 ≤ Znth j l 0

def mono_dec (l : List Int) : Prop :=
  ∀ i j, 0 ≤ i → i < j → j < Zlength l → Znth i l 0 > Znth j l 0

def mono_noninc (l : List Int) : Prop :=
  ∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → Znth i l 0 ≥ Znth j l 0

theorem Forall_Znth {A : Type u} (P : A → Prop) (d : A) (l : List A) :
    Forall P l ↔ (∀ i, 0 ≤ i ∧ i < Zlength l → P (Znth i l d)) := by
  induction l with
  | nil =>
      constructor
      · intro _ i hi; simp only [Zlength_nil] at hi; omega
      · intro _; exact .nil
  | cons a l ih =>
      constructor
      · intro h i hi
        cases h with
        | cons ha hl =>
            by_cases hz : i = 0
            · subst i; simpa using ha
            · rw [Znth_cons d i a l (by omega)]
              exact ih.mp hl (i - 1) (by simp only [Zlength_cons] at hi; omega)
      · intro h
        apply Forall.cons
        · have hn := Zlength_nonneg l
          simpa using h 0 (by simp only [Zlength_cons]; omega)
        · apply ih.mpr
          intro i hi
          have hs := h (i + 1) (by simp only [Zlength_cons]; omega)
          rw [Znth_cons d (i + 1) a l (by omega)] at hs
          simpa using hs

theorem adj_pairs_weak (R : Int → Int → Prop) (l : List Int)
    (Rrefl : ∀ x, R x x)
    (Rtrans : ∀ x y z, R x y → R y z → R x z) :
    (∀ i, 0 ≤ i → i + 1 < Zlength l → R (Znth i l 0) (Znth (i + 1) l 0)) →
    ∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → R (Znth i l 0) (Znth j l 0) := by
  intro ha
  have key : ∀ (d : Nat) k, 0 ≤ k → k + (d : Int) < Zlength l →
      R (Znth k l 0) (Znth (k + d) l 0) := by
    intro d
    induction d with
    | zero => intro k _ _; simpa using Rrefl (Znth k l 0)
    | succ d ih =>
        intro k hk hb
        have hd := ih k hk (by omega)
        have hn := ha (k + d) (by omega) (by omega)
        have he : k + (d.succ : Int) = (k + d) + 1 := by omega
        rw [he]
        exact Rtrans _ _ _ hd hn
  intro i j hi hij hj
  have hd : i + ((j - i).toNat : Int) = j := by omega
  simpa only [hd] using key (j - i).toNat i hi (by omega)

theorem adj_pairs_strict (R : Int → Int → Prop) (l : List Int)
    (Rtrans : ∀ x y z, R x y → R y z → R x z) :
    (∀ i, 0 ≤ i → i + 1 < Zlength l → R (Znth i l 0) (Znth (i + 1) l 0)) →
    ∀ i j, 0 ≤ i → i < j → j < Zlength l → R (Znth i l 0) (Znth j l 0) := by
  intro ha
  have key : ∀ (d : Nat) k, 0 ≤ k → k + (d : Int) + 1 < Zlength l →
      R (Znth k l 0) (Znth (k + d + 1) l 0) := by
    intro d
    induction d with
    | zero => intro k hk hb; simpa using ha k hk (by simpa using hb)
    | succ d ih =>
        intro k hk hb
        have hd := ih k hk (by omega)
        have hn := ha (k + d + 1) (by omega) (by omega)
        have he : k + (d.succ : Int) + 1 = (k + d + 1) + 1 := by omega
        rw [he]
        exact Rtrans _ _ _ hd hn
  intro i j hi hij hj
  have hd : i + ((j - i - 1).toNat : Int) + 1 = j := by omega
  simpa only [hd] using key (j - i - 1).toNat i hi (by omega)

theorem weak_iff_strict_index (R : Int → Int → Prop) (l : List Int)
    (Rrefl : ∀ x, R x x) :
    (∀ i j, 0 ≤ i → i ≤ j → j < Zlength l → R (Znth i l 0) (Znth j l 0)) ↔
    (∀ i j, 0 ≤ i → i < j → j < Zlength l → R (Znth i l 0) (Znth j l 0)) := by
  constructor
  · intro h i j hi hij hj; exact h i j hi (by omega) hj
  · intro h i j hi hij hj
    by_cases he : i = j
    · subst j; exact Rrefl _
    · exact h i j hi (by omega) hj

private theorem index_cons_iff (R : Int → Int → Prop) (x : Int) (l : List Int) :
    (∀ i j, 0 ≤ i → i < j → j < Zlength (x :: l) →
      R (Znth i (x :: l) 0) (Znth j (x :: l) 0)) ↔
    Forall (R x) l ∧
      (∀ i j, 0 ≤ i → i < j → j < Zlength l → R (Znth i l 0) (Znth j l 0)) := by
  constructor
  · intro h
    constructor
    · apply (Forall_Znth (R x) 0 l).mpr
      intro i hi
      have hs := h 0 (i + 1) (by omega) (by omega) (by simp only [Zlength_cons]; omega)
      rw [Znth0_cons, Znth_cons 0 (i + 1) x l (by omega)] at hs
      simpa using hs
    · intro i j hi hij hj
      have hs := h (i + 1) (j + 1) (by omega) (by omega) (by simp only [Zlength_cons]; omega)
      rw [Znth_cons 0 (i + 1) x l (by omega), Znth_cons 0 (j + 1) x l (by omega)] at hs
      simpa using hs
  · rintro ⟨hf, ht⟩ i j hi hij hj
    simp only [Zlength_cons] at hj
    rw [Znth_cons 0 j x l (by omega)]
    by_cases hz : i = 0
    · subst i
      rw [Znth0_cons]
      exact (Forall_Znth (R x) 0 l).mp hf (j - 1) (by omega)
    · rw [Znth_cons 0 i x l (by omega)]
      exact ht (i - 1) (j - 1) (by omega) (by omega) (by omega)

inductive mono_chain (R : Int → Int → Prop) : List Int → Prop where
  | mono_chain_nil : mono_chain R []
  | mono_chain_cons (x l) : mono_chain R l → Forall (R x) l → mono_chain R (x :: l)

@[match_pattern] abbrev mono_chain_nil (R : Int → Int → Prop) : mono_chain R [] :=
  .mono_chain_nil

@[match_pattern] abbrev mono_chain_cons (R : Int → Int → Prop) (x l)
    (ht : mono_chain R l) (hf : Forall (R x) l) : mono_chain R (x :: l) :=
  .mono_chain_cons x l ht hf

theorem mono_chain_cons_iff (R : Int → Int → Prop) (x : Int) (l : List Int) :
    mono_chain R (x :: l) ↔ Forall (R x) l ∧ mono_chain R l := by
  constructor
  · intro h; cases h with | mono_chain_cons _ _ ht hf => exact ⟨hf, ht⟩
  · rintro ⟨hf, ht⟩; exact .mono_chain_cons x l ht hf

theorem mono_chain_iff_index (R : Int → Int → Prop) (l : List Int) :
    mono_chain R l ↔
    (∀ i j, 0 ≤ i → i < j → j < Zlength l → R (Znth i l 0) (Znth j l 0)) := by
  induction l with
  | nil =>
      constructor
      · intro _ i j hi hij hj; simp only [Zlength_nil] at hj; omega
      · intro _; exact .mono_chain_nil
  | cons x l ih => rw [mono_chain_cons_iff, index_cons_iff, ih]

theorem mono_chain_app (R : Int → Int → Prop) (l1 l2 : List Int) :
    mono_chain R (l1 ++ l2) ↔ mono_chain R l1 ∧ mono_chain R l2 ∧
      (∀ a b, In a l1 → In b l2 → R a b) := by
  induction l1 with
  | nil => simp only [List.nil_append, In, List.not_mem_nil, false_implies, implies_true,
      and_true, and_iff_right (@mono_chain_nil R)]
  | cons x l1 ih =>
      simp only [List.cons_append, mono_chain_cons_iff, ih, Forall.iff_forall_mem,
        List.mem_append, In, List.mem_cons]
      constructor
      · rintro ⟨hf, hl, hr, hc⟩
        exact ⟨⟨fun a ha => hf a (Or.inl ha), hl⟩, hr,
          fun a b ha hb => ha.elim (fun h => h ▸ hf b (Or.inr hb)) (fun h => hc a b h hb)⟩
      · rintro ⟨⟨hf, hl⟩, hr, hc⟩
        exact ⟨fun a ha => ha.elim (hf a) (fun h => hc x a (Or.inl rfl) h),
          hl, hr, fun a b ha hb => hc a b (Or.inr ha) hb⟩


theorem mono_inc_nil : mono_inc [] := by
  intro i j hi hij hj; simp only [Zlength_nil] at hj; omega

theorem mono_inc_single (x : Int) : mono_inc [x] := by
  intro i j hi hij hj
  simp only [Zlength_cons, Zlength_nil] at hj
  omega

theorem mono_inc_cons (x : Int) (l : List Int) :
    mono_inc (x :: l) ↔ Forall (fun y => x < y) l ∧ mono_inc l := by
  exact index_cons_iff _ x l

theorem mono_inc_iff_adjacent (l : List Int) :
    mono_inc l ↔
      (∀ i, 0 ≤ i → i + 1 < Zlength l → Znth i l 0 < Znth (i + 1) l 0) := by
  constructor
  · intro h i hi hb; exact h i (i + 1) hi (by omega) hb
  · exact adj_pairs_strict _ l (by intros; omega)

theorem mono_nondec_nil : mono_nondec [] := by
  intro i j hi hij hj; simp only [Zlength_nil] at hj; omega

theorem mono_nondec_single (x : Int) : mono_nondec [x] := by
  intro i j hi hij hj
  simp only [Zlength_cons, Zlength_nil] at hj
  have he : i = 0 := by omega
  have hf : j = 0 := by omega
  subst i; subst j; exact Int.le_refl _

theorem mono_nondec_cons (x : Int) (l : List Int) :
    mono_nondec (x :: l) ↔ Forall (fun y => x ≤ y) l ∧ mono_nondec l := by
  unfold mono_nondec
  rw [weak_iff_strict_index (fun a b => a ≤ b) (x :: l) (fun _ => Int.le_refl _),
    weak_iff_strict_index (fun a b => a ≤ b) l (fun _ => Int.le_refl _)]
  exact index_cons_iff _ x l

theorem mono_nondec_iff_adjacent (l : List Int) :
    mono_nondec l ↔
      (∀ i, 0 ≤ i → i + 1 < Zlength l → Znth i l 0 ≤ Znth (i + 1) l 0) := by
  constructor
  · intro h i hi hb; exact h i (i + 1) hi (by omega) hb
  · exact adj_pairs_weak _ l (fun _ => Int.le_refl _) (by intros; omega)

theorem mono_dec_nil : mono_dec [] := by
  intro i j hi hij hj; simp only [Zlength_nil] at hj; omega

theorem mono_dec_single (x : Int) : mono_dec [x] := by
  intro i j hi hij hj
  simp only [Zlength_cons, Zlength_nil] at hj
  omega

theorem mono_dec_cons (x : Int) (l : List Int) :
    mono_dec (x :: l) ↔ Forall (fun y => x > y) l ∧ mono_dec l := by
  exact index_cons_iff _ x l

theorem mono_dec_iff_adjacent (l : List Int) :
    mono_dec l ↔
      (∀ i, 0 ≤ i → i + 1 < Zlength l → Znth i l 0 > Znth (i + 1) l 0) := by
  constructor
  · intro h i hi hb; exact h i (i + 1) hi (by omega) hb
  · exact adj_pairs_strict _ l (by intros; omega)

theorem mono_noninc_nil : mono_noninc [] := by
  intro i j hi hij hj; simp only [Zlength_nil] at hj; omega

theorem mono_noninc_single (x : Int) : mono_noninc [x] := by
  intro i j hi hij hj
  simp only [Zlength_cons, Zlength_nil] at hj
  have he : i = 0 := by omega
  have hf : j = 0 := by omega
  subst i; subst j; exact Int.le_refl _

theorem mono_noninc_cons (x : Int) (l : List Int) :
    mono_noninc (x :: l) ↔ Forall (fun y => x ≥ y) l ∧ mono_noninc l := by
  unfold mono_noninc
  rw [weak_iff_strict_index (fun a b => a ≥ b) (x :: l) (fun _ => Int.le_refl _),
    weak_iff_strict_index (fun a b => a ≥ b) l (fun _ => Int.le_refl _)]
  exact index_cons_iff _ x l

theorem mono_noninc_iff_adjacent (l : List Int) :
    mono_noninc l ↔
      (∀ i, 0 ≤ i → i + 1 < Zlength l → Znth i l 0 ≥ Znth (i + 1) l 0) := by
  constructor
  · intro h i hi hb; exact h i (i + 1) hi (by omega) hb
  · exact adj_pairs_weak _ l (fun _ => Int.le_refl _) (by intros; omega)

theorem mono_inc_nondec (l : List Int) (h : mono_inc l) : mono_nondec l := by
  intro i j hi hij hj
  by_cases he : i = j
  · subst j; exact Int.le_refl _
  · have := h i j hi (by omega) hj; omega

theorem mono_dec_noninc (l : List Int) (h : mono_dec l) : mono_noninc l := by
  intro i j hi hij hj
  by_cases he : i = j
  · subst j; exact Int.le_refl _
  · have := h i j hi (by omega) hj; omega

theorem increasing_iff_chain (l : List Int) :
    increasing l ↔ mono_chain (fun a b => a ≤ b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => trivial⟩
  | cons x l ih =>
      rw [mono_chain_cons_iff]
      constructor
      · intro h
        exact ⟨Forall.iff_forall_mem.mpr (fun y hy => increasing_aux_head_le_all_In l x y h hy),
          ih.mp (increasing_aux_tail_increasing l x h)⟩
      · rintro ⟨hf, ht⟩
        cases l with
        | nil => trivial
        | cons y l =>
            exact ⟨hf.mem (by simp), ih.mpr ht⟩

theorem increasing_app (l1 l2 : List Int) :
    increasing (l1 ++ l2) ↔ increasing l1 ∧ increasing l2 ∧
      (∀ a b, In a l1 → In b l2 → a ≤ b) := by
  simp only [increasing_iff_chain, mono_chain_app]

theorem decreasing_iff_chain (l : List Int) :
    decreasing l ↔ mono_chain (fun a b => a ≥ b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => trivial⟩
  | cons x l ih =>
      rw [mono_chain_cons_iff]
      constructor
      · intro h
        exact ⟨Forall.iff_forall_mem.mpr (fun y hy => decreasing_aux_head_ge_all_In l x y h hy),
          ih.mp (decreasing_aux_tail_decreasing l x h)⟩
      · rintro ⟨hf, ht⟩
        cases l with
        | nil => trivial
        | cons y l =>
            exact ⟨hf.mem (by simp), ih.mpr ht⟩

theorem decreasing_app (l1 l2 : List Int) :
    decreasing (l1 ++ l2) ↔ decreasing l1 ∧ decreasing l2 ∧
      (∀ a b, In a l1 → In b l2 → a ≥ b) := by
  simp only [decreasing_iff_chain, mono_chain_app]

theorem strict_decreasing_iff_chain (l : List Int) :
    strict_decreasing l ↔ mono_chain (fun a b => a > b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => trivial⟩
  | cons x l ih =>
      rw [mono_chain_cons_iff]
      constructor
      · intro h
        exact ⟨Forall.iff_forall_mem.mpr (fun y hy => strict_decreasing_aux_head_gt_all_In l x y h hy),
          ih.mp (strict_decreasing_aux_tail_strict_decreasing l x h)⟩
      · rintro ⟨hf, ht⟩
        cases l with
        | nil => trivial
        | cons y l =>
            exact ⟨hf.mem (by simp), ih.mpr ht⟩

theorem strict_decreasing_app (l1 l2 : List Int) :
    strict_decreasing (l1 ++ l2) ↔ strict_decreasing l1 ∧ strict_decreasing l2 ∧
      (∀ a b, In a l1 → In b l2 → a > b) := by
  simp only [strict_decreasing_iff_chain, mono_chain_app]

theorem mono_nondec_iff_increasing (l : List Int) : mono_nondec l ↔ increasing l := by
  rw [increasing_iff_chain, mono_chain_iff_index]
  exact weak_iff_strict_index _ l (fun _ => Int.le_refl _)

theorem mono_dec_iff_strict_decreasing (l : List Int) : mono_dec l ↔ strict_decreasing l := by
  rw [strict_decreasing_iff_chain, mono_chain_iff_index]
  rfl

theorem mono_noninc_iff_decreasing (l : List Int) : mono_noninc l ↔ decreasing l := by
  rw [decreasing_iff_chain, mono_chain_iff_index]
  exact weak_iff_strict_index _ l (fun _ => Int.le_refl _)

inductive mono_inc_ind : List Int → Prop where
  | mono_inc_ind_nil : mono_inc_ind []
  | mono_inc_ind_cons (x l) :
      mono_inc_ind l → Forall (fun y => x < y) l → mono_inc_ind (x :: l)

export mono_inc_ind (mono_inc_ind_nil mono_inc_ind_cons)

theorem mono_inc_ind_iff_chain (l : List Int) :
    mono_inc_ind l ↔ mono_chain (fun a b => a < b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => .mono_inc_ind_nil⟩
  | cons x l ih =>
      constructor
      · intro h
        cases h with
        | mono_inc_ind_cons _ _ ht hf => exact .mono_chain_cons x l (ih.mp ht) hf
      · intro h
        cases h with
        | mono_chain_cons _ _ ht hf => exact .mono_inc_ind_cons x l (ih.mpr ht) hf

theorem mono_inc_ind_app (l1 l2 : List Int) :
    mono_inc_ind (l1 ++ l2) ↔ mono_inc_ind l1 ∧ mono_inc_ind l2 ∧
      (∀ a b, In a l1 → In b l2 → a < b) := by
  simp only [mono_inc_ind_iff_chain, mono_chain_app]

theorem mono_inc_iff_ind (l : List Int) : mono_inc l ↔ mono_inc_ind l := by
  rw [mono_inc_ind_iff_chain, mono_chain_iff_index]
  rfl

inductive mono_dec_ind : List Int → Prop where
  | mono_dec_ind_nil : mono_dec_ind []
  | mono_dec_ind_cons (x l) :
      mono_dec_ind l → Forall (fun y => x > y) l → mono_dec_ind (x :: l)

export mono_dec_ind (mono_dec_ind_nil mono_dec_ind_cons)

theorem mono_dec_ind_iff_chain (l : List Int) :
    mono_dec_ind l ↔ mono_chain (fun a b => a > b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => .mono_dec_ind_nil⟩
  | cons x l ih =>
      constructor
      · intro h
        cases h with
        | mono_dec_ind_cons _ _ ht hf => exact .mono_chain_cons x l (ih.mp ht) hf
      · intro h
        cases h with
        | mono_chain_cons _ _ ht hf => exact .mono_dec_ind_cons x l (ih.mpr ht) hf

theorem mono_dec_ind_app (l1 l2 : List Int) :
    mono_dec_ind (l1 ++ l2) ↔ mono_dec_ind l1 ∧ mono_dec_ind l2 ∧
      (∀ a b, In a l1 → In b l2 → a > b) := by
  simp only [mono_dec_ind_iff_chain, mono_chain_app]

theorem mono_dec_iff_ind (l : List Int) : mono_dec l ↔ mono_dec_ind l := by
  rw [mono_dec_ind_iff_chain, mono_chain_iff_index]
  rfl

inductive mono_noninc_ind : List Int → Prop where
  | mono_noninc_ind_nil : mono_noninc_ind []
  | mono_noninc_ind_cons (x l) :
      mono_noninc_ind l → Forall (fun y => x ≥ y) l → mono_noninc_ind (x :: l)

export mono_noninc_ind (mono_noninc_ind_nil mono_noninc_ind_cons)

theorem mono_noninc_ind_iff_chain (l : List Int) :
    mono_noninc_ind l ↔ mono_chain (fun a b => a ≥ b) l := by
  induction l with
  | nil => exact ⟨fun _ => .mono_chain_nil, fun _ => .mono_noninc_ind_nil⟩
  | cons x l ih =>
      constructor
      · intro h
        cases h with
        | mono_noninc_ind_cons _ _ ht hf => exact .mono_chain_cons x l (ih.mp ht) hf
      · intro h
        cases h with
        | mono_chain_cons _ _ ht hf => exact .mono_noninc_ind_cons x l (ih.mpr ht) hf

theorem mono_noninc_ind_app (l1 l2 : List Int) :
    mono_noninc_ind (l1 ++ l2) ↔ mono_noninc_ind l1 ∧ mono_noninc_ind l2 ∧
      (∀ a b, In a l1 → In b l2 → a ≥ b) := by
  simp only [mono_noninc_ind_iff_chain, mono_chain_app]

theorem mono_noninc_iff_ind (l : List Int) : mono_noninc l ↔ mono_noninc_ind l := by
  rw [mono_noninc_ind_iff_chain, mono_chain_iff_index]
  exact weak_iff_strict_index _ l (fun _ => Int.le_refl _)

end AUXLib
