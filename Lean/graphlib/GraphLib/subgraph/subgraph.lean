import GraphLib.graph_basic
import GraphLib.reachable.reachable_basic
import GraphLib.reachable.reachable_restricted
import GraphLib.reachable.epath
import GraphLib.reachable.path
import ListLib.General.NoDup

namespace GraphLib

universe u u₁ u₂ v w p

def subgraph {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
    [pg1 : Graph G1 V E] [pg2 : Graph G2 V E] (g1 : G1) (g2 : G2) : Prop :=
  ∀ x y e, @step_aux G1 V E pg1 g1 e x y -> @step_aux G2 V E pg2 g2 e x y

structure subgraph2 {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
    [pg1 : Graph G1 V E] [pg2 : Graph G2 V E] (g1 : G1) (g2 : G2) : Prop where
  subgraph2_vertex : ∀ x, @vvalid G1 V E pg1 g1 x -> @vvalid G2 V E pg2 g2 x
  subgraph2_step_aux : ∀ x y e, @step_aux G1 V E pg1 g1 e x y -> @step_aux G2 V E pg2 g2 e x y

structure subgraph_vertex_eq {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
    [pg1 : Graph G1 V E] [pg2 : Graph G2 V E] (g1 : G1) (g2 : G2) : Prop where
  subgraph_vertex : ∀ x, @vvalid G1 V E pg1 g1 x ↔ @vvalid G2 V E pg2 g2 x
  subgraph_step_aux : ∀ x y e, @step_aux G1 V E pg1 g1 e x y -> @step_aux G2 V E pg2 g2 e x y

structure addEdge {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
    [pg1 : Graph G1 V E] [pg2 : Graph G2 V E] (g1 : G1) (g2 : G2) (u v : V) (e : E) : Prop where
  addEdge_vvalid : ∀ x, @vvalid G2 V E pg2 g2 x ↔ @vvalid G1 V E pg1 g1 x ∨ x = u ∨ x = v
  addEdge_evalid : ∀ a, @evalid G2 V E pg2 g2 a ↔ @evalid G1 V E pg1 g1 a ∨ a = e
  addEdge_step_aux : ∀ x y a, @step_aux G2 V E pg2 g2 a x y ↔
    @step_aux G1 V E pg1 g1 a x y ∨ (a = e ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))

class addLeafExist (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] : Prop where
  addLeaf_valid : ∀ (g : G) (u v : V) (e : E), gvalid g -> step_aux g e u v ->
    (∀ w, (∃ a, step_aux g a w v) -> u = w) ->
    ∃ h : G, gvalid h ∧ (vvalid h u ∧ ¬vvalid h v ∧ ¬evalid h e) ∧ addEdge h g u v e

class addEdgeExist (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] : Prop where
  addEdge_valid : ∀ (g : G) (u v : V) (e : E), gvalid g -> vvalid g u -> vvalid g v -> ¬evalid g e ->
    ∃ h : G, gvalid h ∧ addEdge g h u v e
  addEdge_valid_inv : ∀ (g : G) (u v : V) (e : E), gvalid g -> vvalid g u -> vvalid g v -> evalid g e ->
    step_aux g e u v -> ∃ h : G, gvalid h ∧ addEdge h g u v e ∧ (vvalid h u ∧ vvalid h v ∧ ¬evalid h e)

class addEdgeGValid (G : Type u) (V : Type v) (E : Type w)
    [pg : Graph G V E] [gv : GValid G] : Prop where
  addEdge_gvalid : ∀ (g h : G) (u v : V) (e : E), gvalid g -> addEdge g h u v e -> gvalid h

section RecordAPI
variable {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
  [pg1 : Graph G1 V E] [pg2 : Graph G2 V E]

abbrev subgraph2_vertex (g1 : G1) (g2 : G2) := @subgraph2.subgraph2_vertex G1 G2 V E pg1 pg2 g1 g2
abbrev subgraph2_step_aux (g1 : G1) (g2 : G2) := @subgraph2.subgraph2_step_aux G1 G2 V E pg1 pg2 g1 g2
abbrev subgraph_vertex (g1 : G1) (g2 : G2) := @subgraph_vertex_eq.subgraph_vertex G1 G2 V E pg1 pg2 g1 g2
abbrev subgraph_step_aux (g1 : G1) (g2 : G2) := @subgraph_vertex_eq.subgraph_step_aux G1 G2 V E pg1 pg2 g1 g2
abbrev addEdge_vvalid (g1 : G1) (g2 : G2) (u v : V) (e : E) := @addEdge.addEdge_vvalid G1 G2 V E pg1 pg2 g1 g2 u v e
abbrev addEdge_evalid (g1 : G1) (g2 : G2) (u v : V) (e : E) := @addEdge.addEdge_evalid G1 G2 V E pg1 pg2 g1 g2 u v e
abbrev addEdge_step_aux (g1 : G1) (g2 : G2) (u v : V) (e : E) := @addEdge.addEdge_step_aux G1 G2 V E pg1 pg2 g1 g2 u v e
end RecordAPI

abbrev addLeaf_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : addLeafExist G V E] := @addLeafExist.addLeaf_valid G V E pg gv h
abbrev addEdge_valid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : addEdgeExist G V E] := @addEdgeExist.addEdge_valid G V E pg gv h
abbrev addEdge_valid_inv {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : addEdgeExist G V E] := @addEdgeExist.addEdge_valid_inv G V E pg gv h
abbrev addEdge_gvalid {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
    [h : addEdgeGValid G V E] := @addEdgeGValid.addEdge_gvalid G V E pg gv h

@[match_pattern] abbrev Build_subgraph2 (G1 : Type u₁) (G2 : Type u₂) (V : Type v) (E : Type w)
    (pg1 : Graph G1 V E) (pg2 : Graph G2 V E) (g1 : G1) (g2 : G2) := @subgraph2.mk G1 G2 V E pg1 pg2 g1 g2
@[match_pattern] abbrev Build_subgraph_vertex_eq (G1 : Type u₁) (G2 : Type u₂) (V : Type v) (E : Type w)
    (pg1 : Graph G1 V E) (pg2 : Graph G2 V E) (g1 : G1) (g2 : G2) := @subgraph_vertex_eq.mk G1 G2 V E pg1 pg2 g1 g2
@[match_pattern] abbrev Build_addEdge (G1 : Type u₁) (G2 : Type u₂) (V : Type v) (E : Type w)
    (pg1 : Graph G1 V E) (pg2 : Graph G2 V E) (g1 : G1) (g2 : G2) (u v : V) (e : E) := @addEdge.mk G1 G2 V E pg1 pg2 g1 g2 u v e
@[match_pattern] abbrev Build_addEdgeExist (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @addEdgeExist.mk G V E pg gv
@[match_pattern] abbrev Build_addEdgeGValid (G : Type u) (V : Type v) (E : Type w) (pg : Graph G V E) (gv : GValid G) :=
  @addEdgeGValid.mk G V E pg gv

section Subgraph
variable {G1 : Type u₁} {G2 : Type u₂} {V : Type v} {E : Type w}
  [graph1 : Graph G1 V E] [graph2 : Graph G2 V E]

theorem sub_step' (g1 : G1) (g2 : G2) (sub : subgraph g1 g2) (x y : V)
    (h : step g1 x y) : step g2 x y := by
  rcases h with ⟨e, h⟩
  exact ⟨e, sub x y e h⟩

theorem sub_reachable [gvalid1 : GValid G1] [gvalid2 : GValid G2]
    [stepvalid1 : StepValid G1 V E] [stepvalid2 : StepValid G2 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} (sub : subgraph g1 g2) (x y : V)
    (h : reachable g1 x y) : reachable g2 x y := by
  change clos_refl_trans (step g1) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0, rfl⟩
  | hstep a b c hs _ ih => exact clos_refl_trans_cons (sub_step' g1 g2 sub a b hs) ih

theorem sub_reachable_tl [gvalid1 : GValid G1] [gvalid2 : GValid G2]
    [stepvalid1 : StepValid G1 V E] [stepvalid2 : StepValid G2 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} (sub : subgraph g1 g2)
    (P : V -> Prop) (x y : V) (h : reachable_tl P g1 x y) : reachable_tl P g2 x y := by
  change clos_refl_trans (step_tl P g1) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0, rfl⟩
  | hstep a b c hs _ ih => exact clos_refl_trans_cons ⟨sub_step' g1 g2 sub a b hs.1, hs.2⟩ ih

theorem sub_reachable_without [gvalid1 : GValid G1] [gvalid2 : GValid G2]
    [stepvalid1 : StepValid G1 V E] [stepvalid2 : StepValid G2 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} (sub : subgraph g1 g2)
    (e : E) (x y : V) (h : reachable_without g1 e x y) : reachable_without g2 e x y := by
  change clos_refl_trans (step_without g1 e) x y at h
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0, rfl⟩
  | hstep a b c hs _ ih =>
      rcases hs with ⟨f, hf, hn⟩
      exact clos_refl_trans_cons ⟨f, sub a b f hf, hn⟩ ih

theorem sub_reverse [gvalid1 : GValid G1] [gvalid2 : GValid G2]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} {g_valid2 : gvalid g2} (sub : subgraph g1 g2)
    [no_empty_edge1 : NoEmptyEdge G1 V E] [step_aux_unique_undirected2 : StepUniqueUndirected G2 V E]
    (x y : V) (e : E) (hs : step_aux g2 e x y) (he : evalid g1 e) :
    step_aux g1 e x y ∨ step_aux g1 e y x := by
  rcases no_empty_edge g1 e g_valid1 he with ⟨a, b, hab⟩
  rcases step_aux_unique_undirected g2 e x y a b g_valid2 hs (sub a b e hab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hab
  · exact Or.inr hab

theorem evalid_sub_vvalid1 [gvalid1 : GValid G1] [gvalid2 : GValid G2] [stepvalid1 : StepValid G1 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} {g_valid2 : gvalid g2} (sub : subgraph g1 g2)
    [no_empty_edge1 : NoEmptyEdge G1 V E] [step_aux_unique_undirected2 : StepUniqueUndirected G2 V E]
    (u v : V) (e : E) (hs : step_aux g2 e u v) (he : evalid g1 e) : vvalid g1 v := by
  rcases sub_reverse g1 g2 (g_valid1 := g_valid1) (g_valid2 := g_valid2) sub u v e hs he with h | h
  · exact step_vvalid2 g1 e u v h
  · exact step_vvalid1 g1 e v u h

theorem evalid_sub_vvalid2 [gvalid1 : GValid G1] [gvalid2 : GValid G2] [stepvalid1 : StepValid G1 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} {g_valid2 : gvalid g2} (sub : subgraph g1 g2)
    [no_empty_edge1 : NoEmptyEdge G1 V E] [step_aux_unique_undirected2 : StepUniqueUndirected G2 V E]
    (u v : V) (e : E) (hs : step_aux g2 e u v) (he : evalid g1 e) : vvalid g1 u := by
  rcases sub_reverse g1 g2 (g_valid1 := g_valid1) (g_valid2 := g_valid2) sub u v e hs he with h | h
  · exact step_vvalid1 g1 e u v h
  · exact step_vvalid2 g1 e v u h

theorem sub_evalid [gvalid1 : GValid G1] [gvalid2 : GValid G2] [stepvalid2 : StepValid G2 V E]
    (g1 : G1) (g2 : G2) {g_valid1 : gvalid g1} (sub : subgraph g1 g2)
    [no_empty_edge : NoEmptyEdge G1 V E] (e : E) (he : evalid g1 e) : evalid g2 e := by
  rcases GraphLib.no_empty_edge g1 e g_valid1 he with ⟨x, y, hs⟩
  exact step_evalid g2 e x y (sub x y e hs)
end Subgraph

private theorem perm_of_nodup {A : Type u} {xs ys : List A} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  classical
  apply List.perm_iff_count.mpr
  intro a
  simp only [hx.count, hy.count, h a]

section AddLeaf
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]

theorem addEdge_subgraph (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e) : subgraph g1 g2 :=
  fun x y a hs => (Hadd.addEdge_step_aux x y a).mpr (Or.inl hs)

theorem addEdge_new_step_aux (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (x y : V) (a : E) (hs : step_aux g2 a x y) (hne : a ≠ e) : step_aux g1 a x y := by
  rcases (Hadd.addEdge_step_aux x y a).mp hs with h | ⟨he, _⟩
  · exact h
  · exact (hne he).elim

theorem addEdge_new_step_uv (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e) : step_aux g2 e u v :=
  (Hadd.addEdge_step_aux u v e).mpr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)

theorem addEdge_new_step_vu [gv : GValid G] [undirectedgraph : UndirectedGraph G V E]
    (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e) : step_aux g2 e v u :=
  step_sym g2 e u v (addEdge_new_step_uv g1 g2 u v e Hadd)

theorem addEdge_new_vertex_is_leaf [gv : GValid G] [stepvalid : StepValid G V E]
    (g1 g2 : G) (u v : V) (e : E) (Hv : ¬vvalid g1 v) (Hadd : addEdge g1 g2 u v e) :
    ∃ x, (∃ a, step_aux g2 a x v) ∧ ∀ x', (∃ a, step_aux g2 a x' v) -> x = x' := by
  refine ⟨u, ⟨e, addEdge_new_step_uv g1 g2 u v e Hadd⟩, ?_⟩
  rintro x ⟨a, hs⟩
  rcases (Hadd.addEdge_step_aux x v a).mp hs with hs | ⟨_, h | h⟩
  · exact (Hv (step_vvalid2 g1 a x v hs)).elim
  · exact h.1.symm
  · exact h.2.symm.trans h.1.symm

theorem addEdge_vlist_permutation (g1 g2 : G) (u v : V) (e : E)
    (Hu : vvalid g1 u) (Hv : ¬vvalid g1 v) (Hadd : addEdge g1 g2 u v e)
    (vlist1 vlist2 : List V) (hn1 : vlist1.Nodup) (h1 : ∀ x, x ∈ vlist1 ↔ vvalid g1 x)
    (hn2 : vlist2.Nodup) (h2 : ∀ x, x ∈ vlist2 ↔ vvalid g2 x) : vlist2.Perm (v :: vlist1) := by
  apply perm_of_nodup hn2 (List.nodup_cons.mpr ⟨fun h => Hv ((h1 v).mp h), hn1⟩)
  intro x
  rw [h2, Hadd.addEdge_vvalid, List.mem_cons, h1]
  constructor
  · rintro (h | rfl | rfl)
    · exact Or.inr h
    · exact Or.inr Hu
    · exact Or.inl rfl
  · rintro (rfl | h)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl h

theorem addEdge_elist_permutation (g1 g2 : G) (u v : V) (e : E)
    (He : ¬evalid g1 e) (Hadd : addEdge g1 g2 u v e)
    (elist1 elist2 : List E) (hn1 : elist1.Nodup) (h1 : ∀ a, a ∈ elist1 ↔ evalid g1 a)
    (hn2 : elist2.Nodup) (h2 : ∀ a, a ∈ elist2 ↔ evalid g2 a) : elist2.Perm (e :: elist1) := by
  apply perm_of_nodup hn2 (List.nodup_cons.mpr ⟨fun h => He ((h1 e).mp h), hn1⟩)
  intro a
  rw [h2, Hadd.addEdge_evalid, List.mem_cons, h1, or_comm]
end AddLeaf

section AddLeafPaths
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [undirectedgraph : UndirectedGraph G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]

local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)

omit stepvalid undirectedgraph in
theorem addEdge_valid_epath_old_to_new (g1 g2 : G) (u v : V) (e : E)
    (Hadd : addEdge g1 g2 u v e) (x : V) (p : List E) (y : V) (hp : EP g1 x p y) : EP g2 x p y := by
  induction p generalizing x with
  | nil =>
      cases valid_epath_nil_inv g1 x y hp
      exact valid_epath_empty g2 y
  | cons a p ih =>
      rcases valid_epath_cons_inv g1 x a p y hp with ⟨z, hs, hr⟩
      exact valid_epath_cons g2 x a p z y (addEdge_subgraph g1 g2 u v e Hadd x z a hs) (ih z hr)

omit stepvalid undirectedgraph in
theorem addEdge_valid_epath_new_to_old (g1 g2 : G) (u v : V) (e : E)
    (Hadd : addEdge g1 g2 u v e) (x : V) (p : List E) (y : V)
    (hp : EP g2 x p y) (hn : e ∉ p) : EP g1 x p y := by
  induction p generalizing x with
  | nil =>
      cases valid_epath_nil_inv g2 x y hp
      exact valid_epath_empty g1 y
  | cons a p ih =>
      rcases valid_epath_cons_inv g2 x a p y hp with ⟨z, hs, hr⟩
      exact valid_epath_cons g1 x a p z y
        (addEdge_new_step_aux g1 g2 u v e Hadd x z a hs (fun h => hn (by simp [h])))
        (ih z hr (fun h => hn (List.mem_cons_of_mem a h)))

omit undirectedgraph in
theorem addEdge_no_epath_from_new_without_edge (g1 g2 : G) (u v : V) (e : E)
    (Hv : ¬vvalid g1 v) (Hadd : addEdge g1 g2 u v e) (p : List E) (x : V)
    (hp : EP g2 v p x) (hn : e ∉ p) : x = v := by
  cases p with
  | nil => exact (valid_epath_nil_inv g2 v x hp).symm
  | cons a p =>
      rcases valid_epath_cons_inv g2 v a p x hp with ⟨z, hs, _⟩
      have hold := addEdge_new_step_aux g1 g2 u v e Hadd v z a hs (fun h => hn (by simp [h]))
      exact (Hv (step_vvalid1 g1 a v z hold)).elim

theorem addEdge_no_epath_to_new_without_edge (g1 g2 : G) (u v : V) (e : E)
    (Hv : ¬vvalid g1 v) (Hadd : addEdge g1 g2 u v e) (x : V) (p : List E)
    (hp : EP g2 x p v) (hn : e ∉ p) : x = v :=
  addEdge_no_epath_from_new_without_edge g1 g2 u v e Hv Hadd p.reverse x
    (valid_epath_rev g2 x p v hp) (by simpa only [List.mem_reverse] using hn)

theorem addEdge_simple_epath_old_endpoints_not_in_new_edge (g1 g2 : G) (u v : V) (e : E)
    (Hv : ¬vvalid g1 v) (He : ¬evalid g1 e) (Hadd : addEdge g1 g2 u v e)
    (x : V) (p : List E) (y : V) (hx : x ≠ v) (hy : y ≠ v) (hp : SEP g2 x p y) : e ∉ p := by
  intro hin
  rcases List.append_of_mem hin with ⟨l1, l2, rfl⟩
  rcases valid_epath_app_inv g2 x l1 (e :: l2) y hp.1 with ⟨a, h1, hr⟩
  rcases valid_epath_cons_inv g2 a e l2 y hr with ⟨b, hs, h2⟩
  have hn := ListLib.Nodup_split_constructors l1 l2 e hp.2
  rcases (Hadd.addEdge_step_aux a b e).mp hs with hold | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact He (step_evalid g1 e a b hold)
  · subst a b
    exact hy (addEdge_no_epath_from_new_without_edge g1 g2 u v e Hv Hadd l2 y h2 hn.2)
  · subst a b
    exact hx (addEdge_no_epath_to_new_without_edge g1 g2 u v e Hv Hadd x l1 h1 hn.1)

theorem addEdge_simple_cycle_not_in_new_edge (g1 g2 : G) (u v : V) (e : E)
    (Hu : vvalid g1 u) (Hv : ¬vvalid g1 v) (He : ¬evalid g1 e) (Hadd : addEdge g1 g2 u v e)
    (x : V) (p : List E) (hp : SEP g2 x p x) : e ∉ p := by
  intro hin
  rcases List.append_of_mem hin with ⟨l1, l2, rfl⟩
  rcases valid_epath_app_inv g2 x l1 (e :: l2) x hp.1 with ⟨a, h1, hr⟩
  rcases valid_epath_cons_inv g2 a e l2 x hr with ⟨b, hs, h2⟩
  have hn := ListLib.Nodup_split_constructors l1 l2 e hp.2
  rcases (Hadd.addEdge_step_aux a b e).mp hs with hold | ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
  · exact He (step_evalid g1 e a b hold)
  · subst a b
    have hx := addEdge_no_epath_from_new_without_edge g1 g2 u v e Hv Hadd l2 x h2 hn.2
    subst x
    have huv := addEdge_no_epath_from_new_without_edge g1 g2 u v e Hv Hadd l1 u h1 hn.1
    exact Hv (huv ▸ Hu)
  · subst a b
    have hx := addEdge_no_epath_to_new_without_edge g1 g2 u v e Hv Hadd x l1 h1 hn.1
    subst x
    have huv := addEdge_no_epath_to_new_without_edge g1 g2 u v e Hv Hadd u l2 h2 hn.2
    exact Hv (huv ▸ Hu)
end AddLeafPaths

@[instance] noncomputable opaque vlist_bijective {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] [gv : GValid G] [finitegraph : FiniteGraph G V E] : VListBijective G V E :=
  finite_graph_vlist_bijective G V E

-- Coq gives this derivation hint cost 4; keep it behind direct/provider instances.
@[instance 900] noncomputable opaque elist_bijective {G : Type u} {V : Type v} {E : Type w}
    [pg : Graph G V E] [gv : GValid G] [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
    [finitegraph : FiniteGraph G V E] [simplegraph : SimpleGraph G V E] : EListBijective G V E :=
  @finite_egraph_elist_bijective G V E pg gv (finite_graph_finite_egraph G V E)

section AddNewEdge
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E]

theorem addEdge2_vvalid_iff (g1 g2 : G) (u v : V) (e : E) (Hu : vvalid g1 u) (Hv : vvalid g1 v)
    (Hadd : addEdge g1 g2 u v e) (x : V) : vvalid g2 x ↔ vvalid g1 x := by
  rw [Hadd.addEdge_vvalid]
  constructor
  · rintro (h | rfl | rfl) <;> assumption
  · exact Or.inl

theorem addEdge2_evalid_iff (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (a : E) : evalid g2 a ↔ evalid g1 a ∨ a = e := Hadd.addEdge_evalid a

theorem addEdge2_old_step (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (x y : V) (a : E) (hs : step_aux g1 a x y) : step_aux g2 a x y :=
  addEdge_subgraph g1 g2 u v e Hadd x y a hs

theorem addEdge2_new_step_uv (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e) : step_aux g2 e u v :=
  addEdge_new_step_uv g1 g2 u v e Hadd

theorem addEdge2_new_step_vu (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e) : step_aux g2 e v u :=
  (Hadd.addEdge_step_aux v u e).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)

theorem addEdge2_keep_step (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (x y : V) (a : E) (hs : step_aux g2 a x y) (hn : a ≠ e) : step_aux g1 a x y :=
  addEdge_new_step_aux g1 g2 u v e Hadd x y a hs hn

theorem addEdge2_vlist_permutation [gv : GValid G] [finitegraph : FiniteGraph G V E]
    (g1 g2 : G) {g_valid1 : gvalid g1} {g_valid2 : gvalid g2} (u v : V) (e : E)
    (Hu : vvalid g1 u) (Hv : vvalid g1 v) (Hadd : addEdge g1 g2 u v e) :
    (bijective_listV (h := vlist_bijective) g2).Perm (bijective_listV (h := vlist_bijective) g1) := by
  apply perm_of_nodup (bijective_listV_NoDup g2 g_valid2) (bijective_listV_NoDup g1 g_valid1)
  intro x
  rw [bijective_vertices g2 g_valid2, bijective_vertices g1 g_valid1]
  exact addEdge2_vvalid_iff g1 g2 u v e Hu Hv Hadd x

theorem addEdge2_elist_permutation [gv : GValid G] [stepvalid : StepValid G V E]
    [noemptyedge : NoEmptyEdge G V E] [finitegraph : FiniteGraph G V E] [simplegraph : SimpleGraph G V E]
    (g1 g2 : G) {g_valid1 : gvalid g1} {g_valid2 : gvalid g2} (u v : V) (e : E)
    (He : ¬evalid g1 e) (Hadd : addEdge g1 g2 u v e) :
    (bijective_listE (h := elist_bijective) g2).Perm (e :: bijective_listE (h := elist_bijective) g1) :=
  addEdge_elist_permutation g1 g2 u v e He Hadd _ _
    (bijective_listE_NoDup g1 g_valid1) (bijective_edges g1 g_valid1)
    (bijective_listE_NoDup g2 g_valid2) (bijective_edges g2 g_valid2)
end AddNewEdge

section AddNewEdgePaths
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [step_aux_unique_undirected : StepUniqueUndirected G V E]
  [undirectedgraph : UndirectedGraph G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]

local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)

omit stepvalid step_aux_unique_undirected undirectedgraph in
theorem addEdge2_valid_epath (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (p : List E) (x y : V) (hp : EP g1 x p y) : EP g2 x p y :=
  addEdge_valid_epath_old_to_new g1 g2 u v e Hadd x p y hp

omit stepvalid step_aux_unique_undirected undirectedgraph in
theorem addEdge2_valid_epath_new_to_old (g1 g2 : G) (u v : V) (e : E) (Hadd : addEdge g1 g2 u v e)
    (p : List E) (x y : V) (hp : EP g2 x p y) (hn : e ∉ p) : EP g1 x p y :=
  addEdge_valid_epath_new_to_old g1 g2 u v e Hadd x p y hp hn

omit step_aux_unique_undirected undirectedgraph in
theorem addEdge2_edge_not_in_old_path (g1 : G) (e : E) (He : ¬evalid g1 e)
    (p : List E) (x y : V) (hp : EP g1 x p y) : e ∉ p := by
  induction p generalizing x with
  | nil => simp
  | cons a p ih =>
      rcases valid_epath_cons_inv g1 x a p y hp with ⟨z, hs, hr⟩
      intro hin
      rcases List.mem_cons.mp hin with rfl | hin
      · exact He (step_evalid g1 e x z hs)
      · exact ih z hr hin

omit stepvalid in
theorem addEdge2_cycle_without_new_edge_simple (g1 g2 : G) {g_valid2 : gvalid g2}
    (u v : V) (e : E) (He : ¬evalid g1 e) (Hadd : addEdge g1 g2 u v e)
    (z : V) (p : List E) (hp : SEP g2 z p z) (hin : e ∈ p) :
    ∃ q, SEP g1 u q v ∧ (∀ a, a ∈ q ↔ a ∈ p ∧ a ≠ e) := by
  rcases List.append_of_mem hin with ⟨p1, p2, rfl⟩
  rcases valid_epath_app_inv g2 z p1 (e :: p2) z hp.1 with ⟨s, hpre, hr⟩
  rcases valid_epath_cons_inv g2 s e p2 z hr with ⟨t, hs, hpost⟩
  have hn := ListLib.Nodup_split_constructors p1 p2 e hp.2
  have hnrot : e ∉ p2 ++ p1 := by simpa only [List.mem_append, not_or] using ⟨hn.2, hn.1⟩
  have hnd : (p2 ++ p1).Nodup := by
    have hcons : (e :: (p1 ++ p2)).Nodup := hp.2.perm List.perm_middle
    exact (List.nodup_cons.mp hcons).2.perm List.perm_append_comm
  have hmem : ∀ a, a ∈ p2 ++ p1 ↔ a ∈ p1 ++ e :: p2 ∧ a ≠ e := by
    intro a
    simp only [List.mem_append, List.mem_cons]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · rcases h with h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
      · intro heq
        subst a
        exact hnrot (List.mem_append.mpr h)
    · rintro ⟨h | rfl | h, hne⟩
      · exact Or.inr h
      · exact (hne rfl).elim
      · exact Or.inl h
  rcases GraphLib.step_aux_unique_undirected g2 e s t u v g_valid2 hs
      (addEdge2_new_step_uv g1 g2 u v e Hadd) with ⟨hsu, htv⟩ | ⟨hsv, hut⟩
  · subst s t
    have hq := addEdge2_valid_epath_new_to_old g1 g2 u v e Hadd (p2 ++ p1) v u
      (valid_epath_app g2 v p2 z p1 u hpost hpre) hnrot
    exact ⟨(p2 ++ p1).reverse, ⟨valid_epath_rev g1 v (p2 ++ p1) u hq,
      hnd.perm (List.reverse_perm _).symm⟩,
      fun a => by simpa only [List.mem_reverse] using hmem a⟩
  · subst s t
    exact ⟨p2 ++ p1, ⟨addEdge2_valid_epath_new_to_old g1 g2 u v e Hadd (p2 ++ p1) u v
      (valid_epath_app g2 u p2 z p1 v hpost hpre) hnrot, hnd⟩, hmem⟩
end AddNewEdgePaths

end GraphLib
