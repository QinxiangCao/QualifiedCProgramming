import AUXLib.ListLib.Base

namespace GraphLib

universe u v w

class Graph (G : Type u) (V : outParam (Type v)) (E : outParam (Type w)) where
  vvalid : G -> V -> Prop
  evalid : G -> E -> Prop
  step_aux : G -> E -> V -> V -> Prop

class GValid (G : Type u) where
  gvalid : G -> Prop

export Graph (vvalid evalid step_aux)
export GValid (gvalid)

class StepValid (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  step_vvalid1 : ∀ (g : G) (e : E) (x y : V), step_aux g e x y -> vvalid g x
  step_vvalid2 : ∀ (g : G) (e : E) (x y : V), step_aux g e x y -> vvalid g y
  step_evalid : ∀ (g : G) (e : E) (x y : V), step_aux g e x y -> evalid g e

class NoEmptyEdge (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  no_empty_edge : ∀ (g : G) (e : E), gvalid g -> evalid g e -> ∃ x y, step_aux g e x y

class UndirectedGraph (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  step_sym : ∀ (g : G) (e : E) (x y : V), step_aux g e x y -> step_aux g e y x

class StepUniqueDirected (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  step_aux_unique : ∀ (g : G) (e : E) (x1 y1 x2 y2 : V),
    gvalid g -> step_aux g e x1 y1 -> step_aux g e x2 y2 -> x1 = x2 ∧ y1 = y2

class StepUniqueUndirected (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  step_aux_unique_undirected : ∀ (g : G) (e : E) (x1 y1 x2 y2 : V),
    gvalid g -> step_aux g e x1 y1 -> step_aux g e x2 y2 ->
      (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ x2 = y1)

class SimpleGraph (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] : Prop where
  no_multiple_edge : ∀ (g : G) (e1 e2 : E) (x y : V),
    gvalid g -> step_aux g e1 x y -> step_aux g e2 x y -> e1 = e2
  no_self_loop : ∀ (g : G) (e : E) (x : V), gvalid g -> ¬step_aux g e x x

class FiniteGraph (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] where
  listV : G -> List V
  finite_vertices : ∀ g, gvalid g -> ∀ v, vvalid g v -> v ∈ listV g

abbrev step_vvalid1 {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : StepValid G V E] := @StepValid.step_vvalid1 G V E pg gv h
abbrev step_vvalid2 {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : StepValid G V E] := @StepValid.step_vvalid2 G V E pg gv h
abbrev step_evalid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : StepValid G V E] := @StepValid.step_evalid G V E pg gv h
abbrev no_empty_edge {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : NoEmptyEdge G V E] := @NoEmptyEdge.no_empty_edge G V E pg gv h
abbrev step_sym {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : UndirectedGraph G V E] := @UndirectedGraph.step_sym G V E pg gv h
abbrev step_aux_unique {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : StepUniqueDirected G V E] := @StepUniqueDirected.step_aux_unique G V E pg gv h
abbrev step_aux_unique_undirected {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : StepUniqueUndirected G V E] := @StepUniqueUndirected.step_aux_unique_undirected G V E pg gv h
abbrev no_multiple_edge {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : SimpleGraph G V E] := @SimpleGraph.no_multiple_edge G V E pg gv h
abbrev no_self_loop {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : SimpleGraph G V E] := @SimpleGraph.no_self_loop G V E pg gv h
abbrev listV {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : FiniteGraph G V E] := @FiniteGraph.listV G V E pg gv h
abbrev finite_vertices {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : FiniteGraph G V E] := @FiniteGraph.finite_vertices G V E pg gv h

noncomputable def valid_NoDup_list {A : Type v} (P : A -> Prop) : List A -> List A
  | [] => []
  | x :: xs =>
      let ys := valid_NoDup_list P xs
      @ite (List A) (P x ∧ x ∉ ys) (Classical.propDecidable _) (x :: ys) ys

theorem valid_NoDup_list_NoDup {A : Type v} (P : A -> Prop) (l : List A) :
    (valid_NoDup_list P l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      simp only [valid_NoDup_list]
      split
      · rename_i h; exact List.nodup_cons.mpr ⟨h.2, ih⟩
      · exact ih

theorem valid_NoDup_list_spec {A : Type v} (P : A -> Prop) (l : List A) (x : A) :
    x ∈ valid_NoDup_list P l ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => simp [valid_NoDup_list]
  | cons a xs ih =>
      classical
      simp only [valid_NoDup_list]
      split
      · rename_i h
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨hx, hp⟩)
          · exact ⟨Or.inl rfl, h.1⟩
          · exact ⟨Or.inr hx, hp⟩
        · rintro ⟨rfl | hx, hp⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hp⟩
      · rename_i h
        rw [ih]
        constructor
        · rintro ⟨hx, hp⟩; exact ⟨List.mem_cons_of_mem _ hx, hp⟩
        · rintro ⟨hx, hp⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · have hin : x ∈ valid_NoDup_list P xs := by
              exact Classical.byContradiction (fun hn => h ⟨hp, hn⟩)
            exact ih.mp hin
          · exact ⟨hx, hp⟩

class VListBijective (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] where
  bijective_listV : G -> List V
  bijective_listV_NoDup : ∀ g, gvalid g -> (bijective_listV g).Nodup
  bijective_vertices : ∀ g, gvalid g -> ∀ v, v ∈ bijective_listV g ↔ vvalid g v

abbrev bijective_listV {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : VListBijective G V E] := @VListBijective.bijective_listV G V E pg gv h
abbrev bijective_listV_NoDup {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : VListBijective G V E] := @VListBijective.bijective_listV_NoDup G V E pg gv h
abbrev bijective_vertices {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : VListBijective G V E] := @VListBijective.bijective_vertices G V E pg gv h

noncomputable def cleaned_listV {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [fg : FiniteGraph G V E] (g : G) : List V := valid_NoDup_list (vvalid g) (listV g)

noncomputable opaque finite_graph_vlist_bijective (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] [fg : FiniteGraph G V E] : VListBijective G V E := by
  refine ⟨cleaned_listV, ?_, ?_⟩
  · intro g _; exact valid_NoDup_list_NoDup _ _
  · intro g hg v
    change v ∈ valid_NoDup_list (vvalid g) (listV g) ↔ vvalid g v
    rw [valid_NoDup_list_spec]
    exact ⟨And.right, fun hv => ⟨finite_vertices g hg v hv, hv⟩⟩

class FiniteEGraph (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] where
  listE : G -> List E
  finite_edges : ∀ g, gvalid g -> ∀ e, evalid g e -> e ∈ listE g

class EListBijective (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E] [gv : GValid G] where
  bijective_listE : G -> List E
  bijective_listE_NoDup : ∀ g, gvalid g -> (bijective_listE g).Nodup
  bijective_edges : ∀ g, gvalid g -> ∀ e, e ∈ bijective_listE g ↔ evalid g e

abbrev listE {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : FiniteEGraph G V E] := @FiniteEGraph.listE G V E pg gv h
abbrev finite_edges {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : FiniteEGraph G V E] := @FiniteEGraph.finite_edges G V E pg gv h
abbrev bijective_listE {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : EListBijective G V E] := @EListBijective.bijective_listE G V E pg gv h
abbrev bijective_listE_NoDup {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : EListBijective G V E] := @EListBijective.bijective_listE_NoDup G V E pg gv h
abbrev bijective_edges {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : EListBijective G V E] := @EListBijective.bijective_edges G V E pg gv h

noncomputable def cleaned_listE {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [fg : FiniteEGraph G V E] (g : G) : List E := valid_NoDup_list (evalid g) (listE g)

noncomputable opaque finite_egraph_elist_bijective (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] [fg : FiniteEGraph G V E] : EListBijective G V E := by
  refine ⟨cleaned_listE, ?_, ?_⟩
  · intro g _; exact valid_NoDup_list_NoDup _ _
  · intro g hg e
    change e ∈ valid_NoDup_list (evalid g) (listE g) ↔ evalid g e
    rw [valid_NoDup_list_spec]
    exact ⟨And.right, fun he => ⟨finite_edges g hg e he, he⟩⟩

noncomputable def edge_between_list {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    (g : G) (x y : V) : List E :=
  @dite (List E) (∃ e, step_aux g e x y) (Classical.propDecidable _)
    (fun h => [Classical.choose h]) (fun _ => [])

noncomputable def raw_listE_from_vlist {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    (g : G) (vl : List V) : List E :=
  vl.flatMap (fun x => vl.flatMap (fun y => edge_between_list g x y))

theorem edge_between_list_intro {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sg : SimpleGraph G V E] (g : G) (x y : V) (e : E)
    (hg : gvalid g) (hs : step_aux g e x y) : e ∈ edge_between_list g x y := by
  have he : ∃ e, step_aux g e x y := ⟨e, hs⟩
  simp only [edge_between_list, dif_pos he, List.mem_singleton]
  exact no_multiple_edge g e (Classical.choose he) x y hg hs (Classical.choose_spec he)

theorem raw_listE_from_vlist_intro {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [sg : SimpleGraph G V E] (g : G) (vl : List V) (x y : V) (e : E)
    (hg : gvalid g) (hx : x ∈ vl) (hy : y ∈ vl) (hs : step_aux g e x y) :
    e ∈ raw_listE_from_vlist g vl := by
  exact List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr
    ⟨y, hy, edge_between_list_intro g x y e hg hs⟩⟩

noncomputable def listE_from_finite_graph {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]
    [gv : GValid G] [fg : FiniteGraph G V E] (g : G) : List E :=
  raw_listE_from_vlist g (listV g)

noncomputable opaque finite_graph_finite_egraph (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E]
    [gv : GValid G] [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
    [sg : SimpleGraph G V E] [fg : FiniteGraph G V E] : FiniteEGraph G V E := by
  refine ⟨listE_from_finite_graph, ?_⟩
  intro g hg e he
  obtain ⟨x, y, hs⟩ := no_empty_edge g e hg he
  exact raw_listE_from_vlist_intro g (listV g) x y e hg
    (finite_vertices g hg x (step_vvalid1 g e x y hs))
    (finite_vertices g hg y (step_vvalid2 g e x y hs)) hs

def vertex_num {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [vb : VListBijective G V E] (g : G) : Int := AUXLib.Zlength (bijective_listV g)

def edge_num {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [eb : EListBijective G V E] (g : G) : Int := AUXLib.Zlength (bijective_listE g)

@[match_pattern] abbrev Build_Graph (G : Type u) (V : Type v) (E : Type w) := @Graph.mk G V E
@[match_pattern] abbrev Build_StepValid (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @StepValid.mk G V E pg gv
@[match_pattern] abbrev Build_NoEmptyEdge (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @NoEmptyEdge.mk G V E pg gv
@[match_pattern] abbrev Build_UndirectedGraph (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @UndirectedGraph.mk G V E pg gv
@[match_pattern] abbrev Build_StepUniqueDirected (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @StepUniqueDirected.mk G V E pg gv
@[match_pattern] abbrev Build_StepUniqueUndirected (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @StepUniqueUndirected.mk G V E pg gv
@[match_pattern] abbrev Build_SimpleGraph (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @SimpleGraph.mk G V E pg gv
@[match_pattern] abbrev Build_FiniteGraph (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @FiniteGraph.mk G V E pg gv
@[match_pattern] abbrev Build_VListBijective (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @VListBijective.mk G V E pg gv
@[match_pattern] abbrev Build_FiniteEGraph (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @FiniteEGraph.mk G V E pg gv
@[match_pattern] abbrev Build_EListBijective (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @EListBijective.mk G V E pg gv

end GraphLib
