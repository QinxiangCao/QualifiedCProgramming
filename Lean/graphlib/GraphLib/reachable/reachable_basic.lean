import GraphLib.graph_basic
import GraphLib.Syntax

namespace GraphLib

universe u v w

def step {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] (g : G) (x y : V) : Prop := ∃ e, step_aux g e x y
def reachable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] (g : G) (x y : V) : Prop := clos_refl_trans (step g) x y
def connected {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] (g : G) : Prop :=
  ∀ x y, vvalid g x -> vvalid g y -> reachable g x y

theorem step_trivial {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E]
    (x y : V) (e : E) (h : step_aux g e x y) : step g x y := ⟨e, h⟩

theorem step_rt {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    (g : G) (x y : V) (h : step g x y) : reachable g x y := by
  transitivity_1n y
  · exact h
  · exact ⟨0, rfl⟩

theorem step_vvalid {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] [gv : GValid G] [stepvalid : StepValid G V E]
    (x y : V) (h : step g x y) : vvalid g x ∧ vvalid g y := by
  obtain ⟨e, he⟩ := h
  exact ⟨step_vvalid1 g e x y he, step_vvalid2 g e x y he⟩

theorem reachable_vvalid {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] [gv : GValid G] [stepvalid : StepValid G V E]
    (x y : V) (hne : x ≠ y) (h : reachable g x y) : vvalid g x ∧ vvalid g y := by
  change clos_refl_trans (step g) x y at h
  constructor
  · rcases clos_refl_trans_cases V (step g) h with heq | ⟨z, hxz, _⟩
    · exact (hne heq).elim
    · exact (step_vvalid x z hxz).1
  · revert hne
    induction h using clos_refl_trans_induction_n1 with
    | hrefl x => intro hn; exact (hn rfl).elim
    | hstep x z y _ hzy _ => intro _; exact (step_vvalid z y hzy).2

theorem step_reachable_reachable {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] (x y z : V)
    (hs : step g x y) (hr : reachable g y z) : reachable g x z := by
  transitivity_1n y
  · exact hs
  · exact hr

theorem reachable_step_reachable {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] (x y z : V)
    (hr : reachable g x y) (hs : step g y z) : reachable g x z := by
  transitivity_n1 y
  · exact hr
  · exact hs

theorem reachable_trans {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] (x y z : V)
    (hxy : reachable g x y) (hyz : reachable g y z) : reachable g x z :=
  (rt2_trans_ins V (step g)).trans x y z hxy hyz

theorem reachable_step_not_reachable {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] (s x y : V)
    (hsx : reachable g s x) (hsy : ¬reachable g s y) : ¬step g x y :=
  fun hxy => hsy (reachable_step_reachable s x y hsx hxy)

theorem reachable_1n {G : Type u} {V : Type v} {E : Type w} {g : G} [pg : Graph G V E] (x y : V) (h : reachable g x y) :
    (∃ z, step g x z ∧ reachable g z y) ∨ x = y := by
  rcases clos_refl_trans_cases V (step g) h with heq | hs
  · exact Or.inr heq
  · exact Or.inl hs

end GraphLib
