import SetsClass.SetsDomain
import AUXLib.ListLib.Base

namespace AUXLib

universe u v i j
open Sets

def listset {A : Type u} (l : List A) : A → Prop := fun x => In x l

theorem listset_nil {A : Type u} : equiv (listset ([] : List A)) empty := by
  intro x
  exact ⟨List.not_mem_nil, False.elim⟩

theorem listset_cons {A : Type u} (x : A) (l : List A) :
    equiv (listset (x :: l)) (union (singleton x) (listset l)) := by
  intro y
  change y ∈ x :: l ↔ x = y ∨ y ∈ l
  rw [List.mem_cons, eq_comm]

theorem listset_app {A : Type u} (l1 l2 : List A) :
    equiv (listset (l1 ++ l2)) (union (listset l1) (listset l2)) := by
  intro x
  exact List.mem_append

theorem listset_subset {A : Type u} (l1 l2 : List A) :
    included (listset l1) (listset l2) ↔ incl l1 l2 := Iff.rfl

def list_setequiv {A : Type u} (l1 l2 : List A) : Prop := incl l1 l2 ∧ incl l2 l1

instance list_setequiv_equivalence {A : Type u} : Equivalence (@list_setequiv A) where
  refl _ := ⟨fun _ h => h, fun _ h => h⟩
  symm _ _ h := ⟨h.2, h.1⟩
  trans _ _ _ h k := ⟨fun x h' => k.1 x (h.1 x h'), fun x h' => h.2 x (k.2 x h')⟩

private theorem equiv_of_bounds {T : Type u} [SETS.{u,i,j} T] [SETS_Properties T]
    {x y : T} (h : included x y) (k : included y x) : equiv x y :=
  (Sets_equiv_Sets_included _ _).2 ⟨h, k⟩

section General

variable {T : Type u} [SETS.{u,i,u} T] [SETS_Properties T]

theorem Sets_general_union_singleton (x : T) : equiv (general_union (singleton x)) x := by
  apply equiv_of_bounds
  · apply Sets_general_union_included
    rintro y ⟨⟩
    exact Sets_included_refl.refl _
  · exact Sets_included_general_union _ _ rfl

theorem Sets_general_union_mono (x y : T → Prop) (h : included x y) :
    included (general_union x) (general_union y) :=
  Sets_general_union_included _ _ fun z hz => Sets_included_general_union _ _ (h z hz)

theorem Sets_general_union_union (x y : T → Prop) :
    equiv (general_union (union x y)) (union (general_union x) (general_union y)) := by
  apply equiv_of_bounds
  · apply Sets_general_union_included
    rintro z (hx | hy)
    · exact Sets_included_trans.trans _ _ _ (Sets_included_general_union _ _ hx) (Sets_included_union1 _ _)
    · exact Sets_included_trans.trans _ _ _ (Sets_included_general_union _ _ hy) (Sets_included_union2 _ _)
  · apply Sets_union_included
    · exact Sets_general_union_mono _ _ fun _ hx => Or.inl hx
    · exact Sets_general_union_mono _ _ fun _ hy => Or.inr hy

theorem Sets_general_intersect_empty : equiv (general_intersect (empty : T → Prop)) (full : T) :=
  equiv_of_bounds (Sets_included_full _) (Sets_included_general_intersect _ _ fun _ h => False.elim h)

theorem Sets_general_intersect_singleton (x : T) : equiv (general_intersect (singleton x)) x := by
  apply equiv_of_bounds
  · exact Sets_general_intersect_included _ _ rfl
  · apply Sets_included_general_intersect
    rintro y ⟨⟩
    exact Sets_included_refl.refl _

theorem Sets_general_intersect_mono (x y : T → Prop) (h : included x y) :
    included (general_intersect y) (general_intersect x) :=
  Sets_included_general_intersect _ _ fun z hz => Sets_general_intersect_included _ _ (h z hz)

theorem Sets_general_intersect_union (x y : T → Prop) :
    equiv (general_intersect (union x y)) (intersect (general_intersect x) (general_intersect y)) := by
  apply equiv_of_bounds
  · apply Sets_included_intersect
    · exact Sets_general_intersect_mono _ _ fun _ hx => Or.inl hx
    · exact Sets_general_intersect_mono _ _ fun _ hy => Or.inr hy
  · apply Sets_included_general_intersect
    rintro z (hx | hy)
    · exact Sets_included_trans.trans _ _ _ (Sets_intersect_included1 _ _) (Sets_general_intersect_included _ _ hx)
    · exact Sets_included_trans.trans _ _ _ (Sets_intersect_included2 _ _) (Sets_general_intersect_included _ _ hy)

end General

section Folds

variable {T : Type u} [SETS.{u,i,j} T]

def list_union (l : List T) : T := l.foldl union empty
def list_intersect (l : List T) : T := l.foldl intersect full

variable [SETS_Properties T]

private theorem union_bounds (a b c : T) :
    included (union a b) c ↔ included a c ∧ included b c :=
  ⟨fun h => ⟨Sets_included_trans.trans _ _ _ (Sets_included_union1 _ _) h,
             Sets_included_trans.trans _ _ _ (Sets_included_union2 _ _) h⟩,
   fun h => Sets_union_included _ _ _ h.1 h.2⟩

private theorem intersect_bounds (a b c : T) :
    included c (intersect a b) ↔ included c a ∧ included c b :=
  ⟨fun h => ⟨Sets_included_trans.trans _ _ _ h (Sets_intersect_included1 _ _),
             Sets_included_trans.trans _ _ _ h (Sets_intersect_included2 _ _)⟩,
   fun h => Sets_included_intersect _ _ _ h.1 h.2⟩

private theorem fold_union_bounds (l : List T) (a z : T) :
    included (l.foldl union a) z ↔ included a z ∧ ∀ x ∈ l, included x z := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, union_bounds, and_assoc]

private theorem fold_intersect_bounds (l : List T) (a z : T) :
    included z (l.foldl intersect a) ↔ included z a ∧ ∀ x ∈ l, included z x := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, intersect_bounds, and_assoc]

private theorem list_union_bounds (l : List T) (z : T) :
    included (list_union l) z ↔ ∀ x ∈ l, included x z := by
  rw [list_union, fold_union_bounds]
  exact and_iff_right (Sets_empty_included z)

private theorem list_intersect_bounds (l : List T) (z : T) :
    included z (list_intersect l) ↔ ∀ x ∈ l, included z x := by
  rw [list_intersect, fold_intersect_bounds]
  exact and_iff_right (Sets_included_full z)

private theorem upper_ext (x y : T) (h : ∀ z, included x z ↔ included y z) : equiv x y :=
  equiv_of_bounds ((h y).2 (Sets_included_refl.refl _)) ((h x).1 (Sets_included_refl.refl _))

private theorem lower_ext (x y : T) (h : ∀ z, included z x ↔ included z y) : equiv x y :=
  equiv_of_bounds ((h x).1 (Sets_included_refl.refl _)) ((h y).2 (Sets_included_refl.refl _))

theorem list_union_nil : equiv (list_union ([] : List T)) empty := Sets_equiv_refl _
theorem list_intersect_nil : equiv (list_intersect ([] : List T)) full := Sets_equiv_refl _

theorem list_union_app (l1 l2 : List T) :
    equiv (list_union (l1 ++ l2)) (union (list_union l1) (list_union l2)) := by
  apply upper_ext
  intro z
  simp [union_bounds, list_union_bounds, or_imp, forall_and]

theorem list_intersect_app (l1 l2 : List T) :
    equiv (list_intersect (l1 ++ l2)) (intersect (list_intersect l1) (list_intersect l2)) := by
  apply lower_ext
  intro z
  simp [intersect_bounds, list_intersect_bounds, or_imp, forall_and]

theorem list_union_singleton (x : T) : equiv (list_union [x]) x := by
  exact upper_ext _ _ fun z => by simp [list_union_bounds]

theorem list_intersect_singleton (x : T) : equiv (list_intersect [x]) x := by
  exact lower_ext _ _ fun z => by simp [list_intersect_bounds]

theorem list_union_cons (x : T) (l : List T) : equiv (list_union (x :: l)) (union x (list_union l)) := by
  exact upper_ext _ _ fun z => by simp [union_bounds, list_union_bounds, or_imp, forall_and]

theorem list_intersect_cons (x : T) (l : List T) : equiv (list_intersect (x :: l)) (intersect x (list_intersect l)) := by
  exact lower_ext _ _ fun z => by simp [intersect_bounds, list_intersect_bounds, or_imp, forall_and]

theorem list_union_map_mono {A : Type v} (f g : A → T) (l : List A)
    (h : Forall (fun x => included (f x) (g x)) l) :
    included (list_union (l.map f)) (list_union (l.map g)) := by
  apply (list_union_bounds _ _).2
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  apply Sets_included_trans.trans _ (g x) _
  · exact h.mem hx
  · exact (list_union_bounds _ _).1 (Sets_included_refl.refl _) _ (List.mem_map.mpr ⟨_, hx, rfl⟩)

end Folds

section GeneralFolds
variable {T : Type u} [SETS.{u,i,u} T] [SETS_Properties T]

theorem list_union_listset (l : List T) : equiv (list_union l) (general_union (listset l)) := by
  apply equiv_of_bounds
  · exact (list_union_bounds _ _).2 fun x hx => Sets_included_general_union _ _ hx
  · exact Sets_general_union_included _ _ ((list_union_bounds _ _).1 (Sets_included_refl.refl _))

theorem list_intersect_listset (l : List T) : equiv (list_intersect l) (general_intersect (listset l)) := by
  apply equiv_of_bounds
  · exact Sets_included_general_intersect _ _ ((list_intersect_bounds _ _).1 (Sets_included_refl.refl _))
  · exact (list_intersect_bounds _ _).2 fun x hx => Sets_general_intersect_included _ _ hx

end GeneralFolds

end AUXLib
