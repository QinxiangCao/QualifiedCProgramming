import GraphLib.reachable.reachable_basic

namespace GraphLib

universe u v w

open SetsNotation

def step_without {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g0 : G) (e : E) (x y : V) : Prop :=
  ∃ e0, step_aux g0 e0 x y ∧ e ≠ e0
def reachable_without {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g0 : G) (e : E) (x y : V) : Prop :=
  clos_refl_trans (step_without g0 e) x y
def is_bridge {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g0 : G) (e : E) : Prop :=
  ∀ x y, step_aux g0 e x y -> ¬reachable_without g0 e x y

theorem step_without_rt {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    (e : E) (x y : V) (h : step_without g e x y) :
    reachable_without g e x y := by
  transitivity_1n y
  · exact h
  · exact ⟨0, rfl⟩

def step_tl {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E]
    (P : V -> Prop) (g : G) (x y : V) : Prop := step g x y ∧ P y
def reachable_tl {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (P : V -> Prop) (g : G) (x y : V) : Prop :=
  clos_refl_trans (step_tl P g) x y

theorem step_tl_rt {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    (P : V -> Prop) (x y : V) (h : step_tl P g x y) :
    reachable_tl P g x y := by
  transitivity_1n y
  · exact h
  · exact ⟨0, rfl⟩

theorem reachable_gt_reachable {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E]
    (g0 : G) (P : V -> Prop) (x y : V)
    (h : reachable_tl P g0 x y) : reachable g0 x y := by
  change clos_refl_trans (step_tl P g0) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hstep _ ih => exact clos_refl_trans_cons hstep.1 ih

def reachable_dfn_gt {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E]
    (P : V -> Nat) (z : Nat) (g : G) (x y : V) : Prop :=
  reachable_tl (fun t => P t ≥ z) g x y

theorem reachable_gt_mono {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] {dfn : V -> Nat}
    (g0 : G) (n1 n2 : Nat) (x y : V)
    (hn : n1 ≥ n2) (h : reachable_dfn_gt dfn n1 g0 x y) :
    reachable_dfn_gt dfn n2 g0 x y := by
  change clos_refl_trans (step_tl (fun t => dfn t ≥ n1) g0) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hstep _ ih =>
      exact clos_refl_trans_cons ⟨hstep.1, Nat.le_trans hn hstep.2⟩ ih

def step_in_eset {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g : G) (eset : E -> Prop) (x y : V) : Prop :=
  ∃ e, step_aux g e x y ∧ e ∈ eset
def reachable_in_eset {G : Type u} {V : Type v} {E : Type w} [graph : Graph G V E] (g : G) (eset : E -> Prop) (x y : V) : Prop :=
  clos_refl_trans (step_in_eset g eset) x y

theorem step_in_eset_emptyset {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    (x y : V) : ¬step_in_eset g ∅ x y := by
  rintro ⟨_, _, h⟩; exact h

theorem reachable_in_eset_emptyset {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E] (x y : V)
    (h : reachable_in_eset g ∅ x y) : x = y := by
  rcases clos_refl_trans_cases V (step_in_eset g ∅) h with heq | ⟨z, hs, _⟩
  · exact heq
  · exact (step_in_eset_emptyset x z hs).elim

theorem step_in_eset_rt {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E] (eset : E -> Prop) (x y : V)
    (h : step_in_eset g eset x y) : reachable_in_eset g eset x y := by
  transitivity_1n y
  · exact h
  · exact ⟨0, rfl⟩

theorem reachable_in_eset_weaken {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    (eset1 eset2 : E -> Prop) (x y : V)
    (hsub : eset1 ⊆ eset2) (h : reachable_in_eset g eset1 x y) :
    reachable_in_eset g eset2 x y := by
  change clos_refl_trans (step_in_eset g eset1) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hs _ ih =>
      obtain ⟨e, he, hmem⟩ := hs
      exact clos_refl_trans_cons ⟨e, he, hsub e hmem⟩ ih

theorem step_in_eset_sym {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    [gv : GValid G] [undirected : UndirectedGraph G V E]
    (eset : E -> Prop) (x y : V) (h : step_in_eset g eset x y) : step_in_eset g eset y x := by
  obtain ⟨e, he, hmem⟩ := h
  exact ⟨e, step_sym g e x y he, hmem⟩

theorem reachable_in_eset_sym {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    [gv : GValid G] [undirected : UndirectedGraph G V E]
    (eset : E -> Prop) (x y : V) (h : reachable_in_eset g eset x y) :
    reachable_in_eset g eset y x := by
  change clos_refl_trans (step_in_eset g eset) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hs _ ih => exact clos_refl_trans_snoc ih (step_in_eset_sym eset x z hs)

theorem reachable_in_eset_trans {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E]
    (eset : E -> Prop) (x y z : V)
    (hxy : reachable_in_eset g eset x y) (hyz : reachable_in_eset g eset y z) :
    reachable_in_eset g eset x z := (rt2_trans_ins V (step_in_eset g eset)).trans x y z hxy hyz

end GraphLib
