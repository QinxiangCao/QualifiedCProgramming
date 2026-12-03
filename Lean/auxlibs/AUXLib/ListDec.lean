import AUXLib.ListLib.Base

namespace AUXLib

universe u v

def remove_eqdec {A : Type u} [EqDec A] (x : A) : List A -> List A
  | [] => []
  | y :: ys => if x = y then remove_eqdec x ys else y :: remove_eqdec x ys

def inb {A : Type u} [EqDec A] (x : A) : List A -> Bool
  | [] => false
  | y :: ys => equiv_decb x y || inb x ys

def inb_true_iff {A : Type u} [EqDec A] (x : A) (l : List A) :
    inb x l = true <-> In x l := by
  induction l with
  | nil => simp [inb]
  | cons y ys ih =>
      by_cases hxy : x = y
      · subst y
        simp [inb, equiv_decb]
      · simp [inb, equiv_decb, hxy, ih]

theorem inb_false_iff {A : Type u} [EqDec A] (x : A) (l : List A) :
    inb x l = false <-> Not (In x l) := by
  constructor
  · intro hf hin
    have ht := (inb_true_iff x l).2 hin
    simp [hf] at ht
  · intro hn
    cases hb : inb x l with
    | false => rfl
    | true => exact False.elim (hn ((inb_true_iff x l).1 hb))

namespace ListDec

export AUXLib (remove_eqdec inb inb_true_iff inb_false_iff)

theorem inb_rev {A : Type u} [EqDec A] (x : A) (l : List A) :
    inb x l.reverse = inb x l := by
  apply Bool.eq_iff_iff.mpr
  simp only [inb_true_iff, In, List.mem_reverse]

instance In_dec {A : Type u} [EqDec A] (x : A) (l : List A) : Decision (In x l) :=
  match h : inb x l with
  | true => .left ((inb_true_iff x l).mp h)
  | false => .right ((inb_false_iff x l).mp h)

instance incl_trans {A : Type u} : Transitive (@incl A) :=
  ⟨fun _ _ _ h₁ h₂ x hx => h₂ x (h₁ x hx)⟩
instance incl_refl {A : Type u} : Reflexive (@incl A) := ⟨fun _ _ h => h⟩

theorem incl_app_iff {A : Type u} (l₁ l₂ l₃ : List A) :
    incl (l₁ ++ l₂) l₃ ↔ incl l₁ l₃ ∧ incl l₂ l₃ := by
  simp [incl, In, List.mem_append, or_imp, forall_and]

def inclb {A : Type u} [EqDec A] (l₁ l₂ : List A) : Bool := l₁.all (fun x => inb x l₂)

theorem inclb_true_iff {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    inclb l₁ l₂ = true ↔ incl l₁ l₂ := by simp [inclb, incl, In, inb_true_iff]

private theorem bool_false_iff {b : Bool} {P : Prop} (h : b = true ↔ P) : b = false ↔ ¬P := by
  cases b <;> simp_all

theorem inclb_false_iff {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    inclb l₁ l₂ = false ↔ ¬ incl l₁ l₂ := bool_false_iff (inclb_true_iff _ _)

theorem inclb_app {A : Type u} [EqDec A] (l₁ l₂ l₃ : List A) :
    inclb (l₁ ++ l₂) l₃ = (inclb l₁ l₃ && inclb l₂ l₃) := List.all_append

def diff {A : Type u} [EqDec A] : List A → List A → List A
  | [], _ => []
  | x :: xs, ys => if inb x ys then diff xs ys else x :: diff xs ys

private theorem diff_filter {A : Type u} [EqDec A] (l k : List A) :
    diff l k = l.filter (fun x => !(inb x k)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : inb x k <;> simp [diff, h, ih]

theorem In_diff {A : Type u} [EqDec A] (x : A) (l₁ l₂ : List A) :
    In x (diff l₁ l₂) ↔ In x l₁ ∧ ¬ In x l₂ := by
  simp [diff_filter, In, inb_false_iff]

theorem diff_app_l {A : Type u} [EqDec A] (l₁ l₂ k : List A) :
    diff (l₁ ++ l₂) k = diff l₁ k ++ diff l₂ k := by simp [diff_filter]

theorem diff_app_r {A : Type u} [EqDec A] (k l₁ l₂ : List A) :
    diff k (l₁ ++ l₂) = diff (diff k l₁) l₂ := by
  simp only [diff_filter, List.filter_filter]
  congr 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [inb_false_iff, In, List.mem_append, not_or]
  exact and_comm

theorem diff_rev_l {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    diff l₁.reverse l₂ = (diff l₁ l₂).reverse := by simp [diff_filter, List.filter_reverse]

theorem diff_rev_r {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    diff l₁ l₂.reverse = diff l₁ l₂ := by simp [diff_filter, inb_rev]

theorem diff_idem {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    diff (diff l₁ l₂) l₂ = diff l₁ l₂ := by simp [diff_filter, List.filter_filter]

theorem diff_incl {A : Type u} [EqDec A] (l₁ l₂ l₃ : List A) (h : incl l₁ (l₂ ++ l₃)) :
    incl (diff l₁ l₂) l₃ := fun x hx =>
  let ⟨hx₁, hx₂⟩ := (In_diff x l₁ l₂).mp hx
  (List.mem_append.mp (h x hx₁)).resolve_left hx₂

def disjoint {A : Type u} (l₁ l₂ : List A) : Prop := ∀ x, In x l₁ → In x l₂ → False

instance disjoint_sym {A : Type u} : Symmetric (@disjoint A) := ⟨fun _ _ h x hx hy => h x hy hx⟩

theorem disjoint_nil_l {A : Type u} (l : List A) : disjoint [] l := by simp [disjoint, In]
theorem disjoint_nil_r {A : Type u} (l : List A) : disjoint l [] := disjoint_sym.symm _ _ (disjoint_nil_l l)

theorem disjoint_cons_l {A : Type u} (x : A) (l₁ l₂ : List A) :
    disjoint (x :: l₁) l₂ ↔ ¬ In x l₂ ∧ disjoint l₁ l₂ := by
  simp [disjoint, In, or_imp, forall_and]

theorem disjoint_cons_r {A : Type u} (x : A) (l₁ l₂ : List A) :
    disjoint l₁ (x :: l₂) ↔ ¬ In x l₁ ∧ disjoint l₁ l₂ := by
  exact (Iff.intro (disjoint_sym.symm _ _) (disjoint_sym.symm _ _)).trans
    ((disjoint_cons_l x l₂ l₁).trans (and_congr_right fun _ => ⟨disjoint_sym.symm _ _, disjoint_sym.symm _ _⟩))

theorem subset_disjoint {A : Type u} (l₁ l₂ l₁' l₂' : List A)
    (h : disjoint l₁ l₂) (h₁ : incl l₁' l₁) (h₂ : incl l₂' l₂) :
    disjoint l₁' l₂' := fun x hx hy => h x (h₁ x hx) (h₂ x hy)

theorem subset_disjoint_l {A : Type u} (l₁ l₂ l₁' : List A) (h : disjoint l₁ l₂)
    (h₁ : incl l₁' l₁) : disjoint l₁' l₂ := subset_disjoint _ _ _ _ h h₁ (incl_refl.refl _)
theorem subset_disjoint_r {A : Type u} (l₁ l₂ l₂' : List A) (h : disjoint l₁ l₂)
    (h₂ : incl l₂' l₂) : disjoint l₁ l₂' := subset_disjoint _ _ _ _ h (incl_refl.refl _) h₂

theorem disjoint_app_l {A : Type u} (l₁ l₂ l₃ : List A) :
    disjoint (l₁ ++ l₂) l₃ ↔ disjoint l₁ l₃ ∧ disjoint l₂ l₃ := by
  simp [disjoint, In, List.mem_append, or_imp, forall_and]
theorem disjoint_app_r {A : Type u} (l₁ l₂ l₃ : List A) :
    disjoint l₁ (l₂ ++ l₃) ↔ disjoint l₁ l₂ ∧ disjoint l₁ l₃ := by
  exact (Iff.intro (disjoint_sym.symm _ _) (disjoint_sym.symm _ _)).trans
    ((disjoint_app_l l₂ l₃ l₁).trans (and_congr
      ⟨disjoint_sym.symm _ _, disjoint_sym.symm _ _⟩ ⟨disjoint_sym.symm _ _, disjoint_sym.symm _ _⟩))

theorem disjoint_notin_r {A : Type u} (l₁ l₂ : List A) (h : disjoint l₁ l₂) :
    ∀ x, In x l₁ → ¬ In x l₂ := h
theorem disjoint_notin_l {A : Type u} (l₁ l₂ : List A) (h : disjoint l₁ l₂) :
    ∀ x, In x l₂ → ¬ In x l₁ := disjoint_sym.symm _ _ h

def disjointb {A : Type u} [EqDec A] (l₁ l₂ : List A) : Bool := l₁.all (fun x => !(inb x l₂))

theorem disjointb_true_iff {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    disjointb l₁ l₂ = true ↔ disjoint l₁ l₂ := by simp [disjointb, disjoint, In, inb_false_iff]

theorem disjointb_false_iff {A : Type u} [EqDec A] (l₁ l₂ : List A) :
    disjointb l₁ l₂ = false ↔ ¬ disjoint l₁ l₂ := bool_false_iff (disjointb_true_iff _ _)

instance disjoint_dec {A : Type u} [EqDec A] (l₁ l₂ : List A) : Decision (disjoint l₁ l₂) :=
  match h : disjointb l₁ l₂ with
  | true => .left ((disjointb_true_iff _ _).mp h)
  | false => .right ((disjointb_false_iff _ _).mp h)

theorem disjoint_diff_id {A : Type u} [EqDec A] (l₁ l₂ : List A) (h : disjoint l₁ l₂) :
    diff l₁ l₂ = l₁ := by
  apply (diff_filter _ _).trans
  apply List.filter_eq_self.mpr
  intro x hx
  simpa using (inb_false_iff _ _).mpr (h x hx)

instance incl_dec {A : Type u} (l₁ l₂ : List A) [EqDec A] : Decision (incl l₁ l₂) :=
  match h : inclb l₁ l₂ with
  | true => .left ((inclb_true_iff _ _).mp h)
  | false => .right ((inclb_false_iff _ _).mp h)

instance NoDup_dec {A : Type u} (l : List A) [EqDec A] : Decision (NoDup l) :=
  match l with
  | [] => .left List.nodup_nil
  | x :: xs =>
    match NoDup_dec xs with
    | .right h => .right fun hn => h (List.nodup_cons.mp hn).2
    | .left hs =>
      match In_dec x xs with
      | .left h => .right fun hn => (List.nodup_cons.mp hn).1 h
      | .right h => .left (List.nodup_cons.mpr ⟨h, hs⟩)

end ListDec
end AUXLib
