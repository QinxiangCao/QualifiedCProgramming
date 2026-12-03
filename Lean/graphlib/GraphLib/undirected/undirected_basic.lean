import GraphLib.reachable.reachable_restricted

namespace GraphLib.undirected.undirected_basic
universe u v w
variable {G : Type u} {V : Type v} {E : Type w} {g : G} [graph : Graph G V E] [gv : GValid G]

theorem step_sym' [undirectedgraph : UndirectedGraph G V E] (x y : V)
    (h : step g x y) : step g y x := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, step_sym g e x y h⟩

section Symmetry
variable [undirectedgraph : UndirectedGraph G V E] [stepuniqueundirected : StepUniqueUndirected G V E]
include stepuniqueundirected

theorem reachable_sym (x y : V) (h : reachable g x y) : reachable g y x := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hs _ ih => exact clos_refl_trans_snoc ih (step_sym' x z hs)

theorem reachable_without_sym (e : E) (x y : V) (h : reachable_without g e x y) :
    reachable_without g e y x := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hs _ ih =>
    obtain ⟨a, ha, hn⟩ := hs
    exact clos_refl_trans_snoc ih ⟨a, step_sym g a x z ha, hn⟩

theorem reachable_gt_sym (P : V -> Prop) (x y : V) (hx : P x) (h : reachable_tl P g x y) :
    reachable_tl P g y x := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep x z y hs _ ih => exact clos_refl_trans_snoc (ih hs.2) ⟨step_sym' x z hs.1, hx⟩
end Symmetry

theorem step_aux_eunique_l [stepuniqueundirected : StepUniqueUndirected G V E] {g_valid : gvalid g}
    (u x y : V) (e : E) (hx : step_aux g e u x) (hy : step_aux g e u y) : x = y := by
  rcases step_aux_unique_undirected g e u x u y g_valid hx hy with h | h
  · exact h.2
  · exact h.2.symm.trans h.1

theorem step_aux_eunique_r [stepuniqueundirected : StepUniqueUndirected G V E] {g_valid : gvalid g}
    (v x y : V) (e : E) (hx : step_aux g e x v) (hy : step_aux g e y v) : x = y := by
  rcases step_aux_unique_undirected g e x v y v g_valid hx hy with h | h
  · exact h.1
  · exact h.1.trans h.2.symm

end GraphLib.undirected.undirected_basic
