import GraphLib.directed.dfstree
import GraphLib.subgraph.subgraph
import GraphLib.undirected.undirected_basic
import GraphLib.Syntax
import MaxMinLib.Interface

namespace GraphLib.examples.tarjan
open AUXLib MaxMinLib GraphLib.directed.rootedtree GraphLib.directed.dfstree
open GraphLib.undirected.undirected_basic
universe v w

structure OriginalGraphType (V : Type v) (E : Type w) : Type (max 1 v w) where
  original_vvalid : V -> Prop
  original_step : E -> Prop
  original_step_fst : E -> V
  original_step_snd : E -> V
  original_listV : List V
abbrev original_vvalid {V : Type v} {E : Type w} := @OriginalGraphType.original_vvalid V E
abbrev original_step {V : Type v} {E : Type w} := @OriginalGraphType.original_step V E
abbrev original_step_fst {V : Type v} {E : Type w} := @OriginalGraphType.original_step_fst V E
abbrev original_step_snd {V : Type v} {E : Type w} := @OriginalGraphType.original_step_snd V E
abbrev original_listV {V : Type v} {E : Type w} := @OriginalGraphType.original_listV V E
@[match_pattern] abbrev Build_OriginalGraphType (V : Type v) (E : Type w) := @OriginalGraphType.mk V E

structure OriginalGraphProp (V : Type v) (E : Type w) (origin : OriginalGraphType V E) : Prop where
  original_step_fst_valid : ∀ e, origin.original_step e -> origin.original_vvalid (origin.original_step_fst e)
  original_step_snd_valid : ∀ e, origin.original_step e -> origin.original_vvalid (origin.original_step_snd e)
  original_finite_vertices : ∀ x, origin.original_vvalid x -> x ∈ origin.original_listV
@[match_pattern] abbrev Build_OriginalGraphProp (V : Type v) (E : Type w) (g : OriginalGraphType V E) :=
  @OriginalGraphProp.mk V E g
abbrev original_step_fst_valid {V : Type v} {E : Type w} (origin : OriginalGraphType V E) := @OriginalGraphProp.original_step_fst_valid V E origin
abbrev original_step_snd_valid {V : Type v} {E : Type w} (origin : OriginalGraphType V E) := @OriginalGraphProp.original_step_snd_valid V E origin
abbrev original_finite_vertices {V : Type v} {E : Type w} (origin : OriginalGraphType V E) := @OriginalGraphProp.original_finite_vertices V E origin

structure original_step_aux {V : Type v} {E : Type w} (g : OriginalGraphType V E) (e : E) (x y : V) : Prop where
  original_vx : original_vvalid g x
  original_vy : original_vvalid g y
  original_ve : original_step g e
  original_vH : (original_step_fst g e = x ∧ original_step_snd g e = y) ∨
    (original_step_fst g e = y ∧ original_step_snd g e = x)
@[match_pattern] abbrev Build_original_step_aux (V : Type v) (E : Type w) (g : OriginalGraphType V E)
    (e : E) (x y : V) := @original_step_aux.mk V E g e x y
abbrev original_vx {V : Type v} {E : Type w} (g : OriginalGraphType V E) (e : E) (x y : V) := @original_step_aux.original_vx V E g e x y
abbrev original_vy {V : Type v} {E : Type w} (g : OriginalGraphType V E) (e : E) (x y : V) := @original_step_aux.original_vy V E g e x y
abbrev original_ve {V : Type v} {E : Type w} (g : OriginalGraphType V E) (e : E) (x y : V) := @original_step_aux.original_ve V E g e x y
abbrev original_vH {V : Type v} {E : Type w} (g : OriginalGraphType V E) (e : E) (x y : V) := @original_step_aux.original_vH V E g e x y

instance OriginalGraph_graph {V : Type v} {E : Type w} : Graph (OriginalGraphType V E) V E :=
  ⟨original_vvalid, original_step, original_step_aux⟩
instance OriginalGraph_gvalid {V : Type v} {E : Type w} : GValid (OriginalGraphType V E) :=
  ⟨OriginalGraphProp V E⟩
instance OriginalGraph_stepvalid {V : Type v} {E : Type w} : StepValid (OriginalGraphType V E) V E :=
  ⟨fun _ _ _ _ h => h.original_vx, fun _ _ _ _ h => h.original_vy, fun _ _ _ _ h => h.original_ve⟩
instance OriginalGraph_noemptyedge {V : Type v} {E : Type w} : NoEmptyEdge (OriginalGraphType V E) V E where
  no_empty_edge g e hg he := ⟨g.original_step_fst e, g.original_step_snd e,
    hg.original_step_fst_valid e he, hg.original_step_snd_valid e he, he, Or.inl ⟨rfl, rfl⟩⟩
instance OriginalGraph_stepuniqueundirected {V : Type v} {E : Type w} :
    StepUniqueUndirected (OriginalGraphType V E) V E where
  step_aux_unique_undirected g e x1 y1 x2 y2 _ h1 h2 := by
    rcases h1.original_vH with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;>
    rcases h2.original_vH with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨h1.symm.trans h3, h2'.symm.trans h4⟩
    · exact Or.inr ⟨h1.symm.trans h3, h4.symm.trans h2'⟩
    · exact Or.inr ⟨h2'.symm.trans h4, h3.symm.trans h1⟩
    · exact Or.inl ⟨h2'.symm.trans h4, h1.symm.trans h3⟩
instance OriginalGraph_undirected {V : Type v} {E : Type w} : UndirectedGraph (OriginalGraphType V E) V E where
  step_sym _ _ _ _ h := ⟨h.original_vy, h.original_vx, h.original_ve, h.original_vH.symm⟩
instance Original_finitegraph {V : Type v} {E : Type w} : FiniteGraph (OriginalGraphType V E) V E :=
  ⟨original_listV, fun _ hg => hg.original_finite_vertices⟩

structure RootedTreeType (V : Type v) (E : Type w) : Type (max 1 v w) where
  vset : V -> Prop
  theroot : V
  parent : V -> V
  edge : V -> Option E
  listV : List V
abbrev vset {V : Type v} {E : Type w} := @RootedTreeType.vset V E
abbrev theroot {V : Type v} {E : Type w} := @RootedTreeType.theroot V E
abbrev parent {V : Type v} {E : Type w} := @RootedTreeType.parent V E
abbrev edge {V : Type v} {E : Type w} := @RootedTreeType.edge V E
abbrev listV {V : Type v} {E : Type w} := @RootedTreeType.listV V E
@[match_pattern] abbrev Build_RootedTreeType (V : Type v) (E : Type w) := @RootedTreeType.mk V E
scoped notation:1024 t ".(vset)" => vset t
scoped notation:1024 t ".(root)" => theroot t
scoped notation:1024 t ".(parent)" => parent t
scoped notation:1024 t ".(edge)" => edge t

structure RootedTreeProp (V : Type v) (E : Type w) (rt : RootedTreeType V E) : Prop where
  root_no_edge : rt.edge rt.theroot = none
  edge_some : ∀ x, rt.vset x -> x ≠ rt.theroot -> ∃ e, rt.edge x = some e
  edge_unique : ∀ x y, rt.vset x -> rt.vset y -> rt.edge x = rt.edge y -> x = y
  root_valid : rt.vset rt.theroot
  parent_valid : ∀ x, rt.vset x -> rt.vset (rt.parent x)
  path_exist : ∀ x, rt.vset x -> clos_refl_trans (fun a b => rt.parent b = a) rt.theroot x
  finite_vertices : ∀ x, rt.vset x -> x ∈ rt.listV
@[match_pattern] abbrev Build_RootedTreeProp (V : Type v) (E : Type w) (rt : RootedTreeType V E) :=
  @RootedTreeProp.mk V E rt
abbrev root_no_edge {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.root_no_edge V E rt
abbrev edge_some {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.edge_some V E rt
abbrev edge_unique {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.edge_unique V E rt
abbrev root_valid {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.root_valid V E rt
abbrev parent_valid {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.parent_valid V E rt
abbrev path_exist {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.path_exist V E rt
abbrev finite_vertices {V : Type v} {E : Type w} (rt : RootedTreeType V E) := @RootedTreeProp.finite_vertices V E rt

def rt_vvalid {V : Type v} {E : Type w} (g : RootedTreeType V E) (x : V) : Prop := g.vset x
def rt_evalid {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) : Prop :=
  ∃ x, g.vset x ∧ g.edge x = some e
structure rt_step_aux {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) (x y : V) : Prop where
  vx : g.vset x
  vy : g.vset y
  ve : g.edge y = some e
  vp : g.parent y = x
@[match_pattern] abbrev Build_rt_step_aux (V : Type v) (E : Type w) (g : RootedTreeType V E)
    (e : E) (x y : V) := @rt_step_aux.mk V E g e x y
abbrev vx {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) (x y : V) := @rt_step_aux.vx V E g e x y
abbrev vy {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) (x y : V) := @rt_step_aux.vy V E g e x y
abbrev ve {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) (x y : V) := @rt_step_aux.ve V E g e x y
abbrev vp {V : Type v} {E : Type w} (g : RootedTreeType V E) (e : E) (x y : V) := @rt_step_aux.vp V E g e x y

instance Rootedtree_graph {V : Type v} {E : Type w} : Graph (RootedTreeType V E) V E :=
  ⟨rt_vvalid, rt_evalid, rt_step_aux⟩
instance Rootedtree_gvalid {V : Type v} {E : Type w} : GValid (RootedTreeType V E) :=
  ⟨RootedTreeProp V E⟩
instance Rootedtree_stepvalid {V : Type v} {E : Type w} : StepValid (RootedTreeType V E) V E :=
  ⟨fun _ _ _ _ h => h.vx, fun _ _ _ _ h => h.vy, fun _ _ _ y h => ⟨y, h.vy, h.ve⟩⟩
instance Rootedtree_noemptyedge {V : Type v} {E : Type w} : NoEmptyEdge (RootedTreeType V E) V E where
  no_empty_edge g e hg he := by
    obtain ⟨x, hx, he⟩ := he
    exact ⟨g.parent x, x, hg.parent_valid x hx, hx, he, rfl⟩
instance Rootedtree_directedgragh {V : Type v} {E : Type w} : StepUniqueDirected (RootedTreeType V E) V E where
  step_aux_unique g _ _ y1 _ y2 hg h1 h2 := by
    have hy := hg.edge_unique y1 y2 h1.vy h2.vy (h1.ve.trans h2.ve.symm)
    exact ⟨h1.vp.symm.trans ((congrArg g.parent hy).trans h2.vp), hy⟩
instance RootedTree_finitegraph {V : Type v} {E : Type w} : FiniteGraph (RootedTreeType V E) V E :=
  ⟨listV, fun _ hg => hg.finite_vertices⟩

private theorem rt_root_reachable {V : Type v} {E : Type w} (g : RootedTreeType V E)
    (hg : gvalid g) (x : V) (hx : vvalid g x) : reachable g g.theroot x := by
  have hp := hg.path_exist x hx
  generalize hr : g.theroot = r at hp
  induction hp using clos_refl_trans_induction_n1 with
  | hrefl x => exact ⟨0, rfl⟩
  | hstep r z x _ hzx ih =>
      by_cases he : x = g.theroot
      · subst x; exact ⟨0, hr.symm⟩
      · have hz : vvalid g z := hzx ▸ hg.parent_valid x hx
        obtain ⟨e, he⟩ := hg.edge_some x hx he
        exact reachable_step_reachable _ _ _ (ih hz hr) ⟨e, hz, hx, he, hzx⟩

instance Rootedtree_forest {V : Type v} {E : Type w} : Forest (RootedTreeType V E) V E where
  father_eunique _ _ _ _ _ _ _ h1 h2 := Option.some.inj (h1.ve.symm.trans h2.ve)
  no_reachable_back_edge g x y hg hxy hyx := by
    have parentUnique : ∀ a b c, step g a c -> step g b c -> a = b := by
      rintro a b c ⟨_, h1⟩ ⟨_, h2⟩
      exact h1.vp.symm.trans h2.vp
    have rootNoParent : ∀ a, ¬step g a g.theroot := by
      rintro a ⟨e, he⟩
      have h := hg.root_no_edge.symm.trans he.ve
      cases h
    have hx : vvalid g x := by obtain ⟨e, he⟩ := hyx; exact he.vy
    have hp := rt_root_reachable g hg x hx
    have acyclic : ∀ z, reachable g g.theroot z -> ∀ t, reachable g z t -> ¬step g t z := by
      intro z hz
      generalize hr : g.theroot = r at hz
      induction hz using clos_refl_trans_induction_n1 with
      | hrefl z => intro t _; exact hr ▸ rootNoParent t
      | hstep r a z _ haz ih =>
          intro t hzt htz
          have he := parentUnique a t z haz htz
          subst t
          have last : z = a ∨ ∃ b, reachable g z b ∧ step g b a := by
            induction hzt using clos_refl_trans_induction_n1 with
            | hrefl z => exact Or.inl rfl
            | hstep z b a hzb hba _ => exact Or.inr ⟨b, hzb, hba⟩
          rcases last with he | ⟨b, hzb, hba⟩
          · subst z; exact ih hr a ⟨0, rfl⟩ haz
          · exact ih hr b (reachable_trans a z b (step_rt g a z haz) hzb) hba
    exact acyclic x hp y hxy hyx

instance Rootedtree_prop {V : Type v} {E : Type w} : RootedTree (RootedTreeType V E) V E :=
  ⟨theroot, fun _ hg => hg.root_valid, fun g x hg hx => rt_root_reachable g hg x hx⟩
instance simple_graph {V : Type v} {E : Type w} : SimpleGraph (RootedTreeType V E) V E where
  no_multiple_edge g e1 e2 x y hg h1 h2 := father_eunique g x x e1 e2 y hg h1 h2
  no_self_loop g e x hg h := no_reachable_back_edge g x x hg ⟨0, rfl⟩ ⟨e, h⟩

section TARJAN
variable {V : Type v} {E : Type w} (g : OriginalGraphType V E)
  (origin_gvalid : gvalid g) (dfstree : RootedTreeType V E) (tree_valid : gvalid dfstree)
  (fg : FiniteGraph (RootedTreeType V E) V E) (sub : subgraph dfstree g)
  (dfn : V -> Nat) (dfnv : dfn_valid dfstree dfn) (low : V -> Nat)

def no_cross_edge : Prop := ∀ x y, reachable g dfstree.theroot x -> reachable g dfstree.theroot y ->
  step g x y -> reachable dfstree x y ∨ reachable dfstree y x
def reachable_visited : Prop := ∀ x, reachable g dfstree.theroot x -> vvalid dfstree x
def step_without_tree (x y : V) : Prop := ∃ e, step_aux g e x y ∧ ¬evalid dfstree e
def subtree_step (y : V) : V -> Prop := fun w => ∃ z, offspring dfstree y z ∧ step_without_tree g dfstree z w
def low_tree (y : V) : V -> Prop := Sets.union (offspring dfstree y) (subtree_step g dfstree y)
def is_low_v (x : V) : Nat -> Prop := min_value_of_subset Nat.le (low_tree g dfstree x) dfn
def is_low (fun_low : V -> Nat) : Prop := ∀ x, vvalid dfstree x -> is_low_v g dfstree dfn x (fun_low x)
def low_valid_v (x : V) (fun_low : V -> Nat) : Prop := min_value_of_subset Nat.le
  (Sets.union (min_value_of_subset Nat.le (step dfstree x) fun_low)
    (min_value_of_subset Nat.le (Sets.union (step_without_tree g dfstree x) (Sets.singleton x)) dfn))
  (fun n => n) (fun_low x)
def low_valid (fun_low : V -> Nat) : Prop := ∀ x, vvalid dfstree x -> low_valid_v g dfstree dfn x fun_low

theorem low_valid1 (hl : is_low g dfstree dfn low) (y z : V) (hy : vvalid dfstree y)
    (hz : offspring dfstree y z) : low y ≤ dfn z := by
  obtain ⟨w, ⟨_, hmin⟩, he⟩ := hl y hy
  exact he ▸ hmin z (Or.inl hz)
theorem low_valid2 (hl : is_low g dfstree dfn low) (y z w : V) (hy : vvalid dfstree y)
    (hz : offspring dfstree y z) (hw : step_without_tree g dfstree z w) : low y ≤ dfn w := by
  obtain ⟨a, ⟨_, hmin⟩, he⟩ := hl y hy
  exact he ▸ hmin w (Or.inr ⟨z, hz, hw⟩)
theorem low_intros (hl : is_low g dfstree dfn low) (y : V) (hy : vvalid dfstree y) :
    (∃ z, offspring dfstree y z ∧ low y = dfn z) ∨
    (∃ z w, offspring dfstree y z ∧ step_without_tree g dfstree z w ∧ low y = dfn w) := by
  obtain ⟨w, ⟨hw, _⟩, he⟩ := hl y hy
  rcases hw with hw | ⟨z, hz, hw⟩
  · exact Or.inl ⟨w, hw, he.symm⟩
  · exact Or.inr ⟨z, w, hz, hw, he.symm⟩
theorem low_witness (w : V) (n : Nat) (h : is_low_v g dfstree dfn w n) :
    ∃ x, low_tree g dfstree w x ∧ dfn x = n := by
  obtain ⟨x, ⟨hx, _⟩, he⟩ := h
  exact ⟨x, hx, he⟩
theorem low_bound (w : V) (n : Nat) (x : V) (h : is_low_v g dfstree dfn w n)
    (hx : low_tree g dfstree w x) : n ≤ dfn x := by
  obtain ⟨y, ⟨_, hmin⟩, he⟩ := h
  exact he ▸ hmin x hx

include tree_valid in
theorem subtree_decompose (u : V) : Sets.equiv (offspring dfstree u)
    (Sets.union (Sets.singleton u) (fun w => ∃ z, step dfstree u z ∧ offspring dfstree z w)) := by
  intro w
  constructor
  · intro h
    by_cases he : u = w
    · exact Or.inl he
    · exact Or.inr (real_offspring (gvalid := tree_valid) u w h he)
  · rintro (rfl | ⟨z, hs, hr⟩)
    · exact ⟨0, rfl⟩
    · exact step_reachable_reachable u z w hs hr

include tree_valid in
theorem subtree_step_decompose (y : V) (_Hvy : vvalid dfstree y) :
    Sets.equiv (subtree_step g dfstree y) (Sets.union (step_without_tree g dfstree y)
      (fun w => ∃ z, step dfstree y z ∧ subtree_step g dfstree z w)) := by
  intro w
  constructor
  · rintro ⟨z, hz, hw⟩
    rcases (subtree_decompose dfstree tree_valid y z).mp hz with hz | ⟨a, ha, haz⟩
    · exact Or.inl (hz.symm ▸ hw)
    · exact Or.inr ⟨a, ha, z, haz, hw⟩
  · rintro (hw | ⟨z, hs, a, ha, hw⟩)
    · exact ⟨y, ⟨0, rfl⟩, hw⟩
    · exact ⟨a, step_reachable_reachable y z a hs ha, hw⟩

include tree_valid in
theorem low_tree_decompose (y : V) (Hvy : vvalid dfstree y) : Sets.equiv (low_tree g dfstree y)
    (Sets.union (Sets.union (Sets.singleton y) (step_without_tree g dfstree y))
      (fun w => ∃ z, step dfstree y z ∧ low_tree g dfstree z w)) := by
  intro w
  constructor
  · rintro (h | h)
    · rcases (subtree_decompose dfstree tree_valid y w).mp h with h | ⟨z, hz, hw⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr ⟨z, hz, Or.inl hw⟩
    · rcases (subtree_step_decompose g dfstree tree_valid y Hvy w).mp h with h | ⟨z, hz, hw⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨z, hz, Or.inr hw⟩
  · rintro ((h | h) | ⟨z, hz, hw | hw⟩)
    · exact Or.inl ((subtree_decompose dfstree tree_valid y w).mpr (Or.inl h))
    · exact Or.inr ((subtree_step_decompose g dfstree tree_valid y Hvy w).mpr (Or.inl h))
    · exact Or.inl (step_reachable_reachable y z w hz hw)
    · exact Or.inr ((subtree_step_decompose g dfstree tree_valid y Hvy w).mpr (Or.inr ⟨z, hz, hw⟩))

theorem low_valid_induction (v : V) (fun_low : V -> Nat)
    (IHv : ∀ w, step dfstree v w -> is_low_v g dfstree dfn w (fun_low w)) :
    Sets.equiv (min_value_of_subset Nat.le (step dfstree v) fun_low)
      (min_value_of_subset Nat.le (fun w => ∃ z, step dfstree v z ∧ low_tree g dfstree z w) dfn) := by
  letI : TotalOrder Nat.le := NatLe_TotalOrder
  have forward : ∀ z, step dfstree v z -> ∃ w,
      (∃ a, step dfstree v a ∧ low_tree g dfstree a w) ∧ dfn w ≤ fun_low z := by
    intro z hz
    obtain ⟨w, hw, he⟩ := low_witness g dfstree dfn z (fun_low z) (IHv z hz)
    exact ⟨w, ⟨z, hz, hw⟩, Nat.le_of_eq he⟩
  have backward : ∀ w, (∃ z, step dfstree v z ∧ low_tree g dfstree z w) ->
      ∃ z, step dfstree v z ∧ fun_low z ≤ dfn w := by
    rintro w ⟨z, hz, hw⟩
    exact ⟨z, hz, low_bound g dfstree dfn z (fun_low z) w (IHv z hz) hw⟩
  intro n
  exact ⟨fun h => min_eq_forward Nat.le fun_low dfn _ _ n h forward backward,
    fun h => min_eq_forward Nat.le dfn fun_low _ _ n h backward forward⟩

include tree_valid in
theorem low_valid_induction_is_low (v : V) (fun_low : V -> Nat) (Hv : vvalid dfstree v)
    (IHv : ∀ w, step dfstree v w -> is_low_v g dfstree dfn w (fun_low w))
    (h : low_valid_v g dfstree dfn v fun_low) : is_low_v g dfstree dfn v (fun_low v) := by
  have equivChild := low_valid_induction g dfstree dfn v fun_low IHv
  have h' : min_value_of_subset Nat.le (Sets.union
      (min_value_of_subset Nat.le (fun w => ∃ z, step dfstree v z ∧ low_tree g dfstree z w) dfn)
      (min_value_of_subset Nat.le (Sets.union (step_without_tree g dfstree v) (Sets.singleton v)) dfn))
      id (fun_low v) := by
    rcases h with ⟨n, ⟨hn, hmin⟩, he⟩
    refine ⟨n, ⟨hn.elim (fun h => Or.inl ((equivChild n).mp h)) Or.inr, ?_⟩, he⟩
    intro m hm
    exact hmin m (hm.elim (fun h => Or.inl ((equivChild m).mpr h)) Or.inr)
  have hu := (min_union_iff dfn (fun w => ∃ z, step dfstree v z ∧ low_tree g dfstree z w)
    (Sets.union (step_without_tree g dfstree v) (Sets.singleton v)) (fun_low v)).mpr h'
  have equivLow (w : V) : ((∃ z, step dfstree v z ∧ low_tree g dfstree z w) ∨
      step_without_tree g dfstree v w ∨ v = w) ↔ low_tree g dfstree v w := by
    have heq : low_tree g dfstree v w ↔ (v = w ∨ step_without_tree g dfstree v w) ∨
        ∃ z, step dfstree v z ∧ low_tree g dfstree z w := low_tree_decompose g dfstree tree_valid v Hv w
    rw [heq]
    exact ⟨fun h => h.elim Or.inr (fun h => Or.inl h.symm),
      fun h => h.elim (fun h => Or.inr h.symm) Or.inl⟩
  obtain ⟨w, ⟨hw, hm⟩, he⟩ := hu
  exact ⟨w, ⟨(equivLow w).mp hw, fun z hz => hm z ((equivLow z).mpr hz)⟩, he⟩

include tree_valid fg in
theorem low_valid_implies_is_low (fun_low : V -> Nat) (h : low_valid g dfstree dfn fun_low) :
    is_low g dfstree dfn fun_low := by
  letI := fg
  apply rooted_tree_induction_bottom_up (gvalid := tree_valid)
    (fun v => vvalid dfstree v -> is_low_v g dfstree dfn v (fun_low v))
  intro v ih hv
  exact low_valid_induction_is_low g dfstree tree_valid dfn v fun_low hv
    (fun w hs => ih w hs (by obtain ⟨e, he⟩ := hs; exact he.vy)) (h v hv)

variable {nocross : no_cross_edge g dfstree} {low_valid : is_low g dfstree dfn low}
include origin_gvalid tree_valid sub dfnv nocross low_valid

private theorem root_reaches_descendant (y z : V) (hy : vvalid dfstree y)
    (hyz : offspring dfstree y z) : reachable g dfstree.theroot z :=
  sub_reachable dfstree g (g_valid1 := tree_valid) sub _ _
    (reachable_trans _ _ _ (root_is_root dfstree y tree_valid hy) hyz)

theorem closed_offspring (x y z : V) (e : E) (hlt : dfn x < low y)
    (he : step_aux dfstree e x y) (hr : reachable_without g e y z) : offspring dfstree y z := by
  classical
  induction hr using clos_refl_trans_induction_n1 with
  | hrefl y => exact ⟨0, rfl⟩
  | hstep y z w _ hzw ih =>
      have hyz := ih hlt he
      obtain ⟨a, ha, hne⟩ := hzw
      have hz := root_reaches_descendant g origin_gvalid dfstree tree_valid sub dfn dfnv low
        (nocross := nocross) (low_valid := low_valid) y z he.vy hyz
      rcases nocross z w hz (reachable_step_reachable _ z w hz ⟨a, ha⟩) ⟨a, ha⟩ with hzw | hwz
      · exact reachable_trans y z w hyz hzw
      · rcases offspring_one_reachable (gvalid := tree_valid) w y z hwz hyz with hyw | hwy
        · exact hyw
        · by_cases hwyEq : w = y
          · subst w; exact ⟨0, rfl⟩
          · have hwx := one_reachable_down_up (gvalid := tree_valid) w x y hwy ⟨e, he⟩ hwyEq
            by_cases hat : evalid dfstree a
            · obtain ⟨z', w', hat⟩ := no_empty_edge dfstree a tree_valid hat
              rcases GraphLib.step_aux_unique_undirected g a z' w' z w origin_gvalid
                (sub z' w' a hat) ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · subst z'; subst w'
                exact reachable_step_reachable y z w hyz ⟨a, hat⟩
              · subst z'; subst w'
                obtain ⟨hzy, hxw⟩ := step_subtree_pair (gvalid := tree_valid) z y x w ⟨a, hat⟩ hyz ⟨e, he⟩ hwx
                subst z; subst x
                exact (hne (father_eunique dfstree w w a e y tree_valid hat he).symm).elim
            · have hlow := low_valid2 g dfstree dfn low low_valid y z w he.vy hyz ⟨a, ha, hat⟩
              have hdfn := dfn_valid_offspring (dfnv := dfnv) w x hwx
              omega

theorem father_unreachable (x y : V) (e : E) (hlt : dfn x < low y)
    (he : step_aux dfstree e x y) : ¬reachable_without g e y x := by
  intro hr
  have hyx := closed_offspring g origin_gvalid dfstree tree_valid sub dfn dfnv low
    (nocross := nocross) (low_valid := low_valid) x y x e hlt he hr
  exact no_reachable_back_edge dfstree y x tree_valid hyx ⟨e, he⟩

theorem tarjan (x y : V) (e : E) (he : step_aux dfstree e x y) :
    is_bridge g e ↔ dfn x < low y := by
  classical
  have hxy : step dfstree x y := ⟨e, he⟩
  have hdfn := dfnv x y hxy
  constructor
  · intro hb
    by_cases hlt : dfn x < low y
    · exact hlt
    · exfalso
      rcases low_intros g dfstree dfn low low_valid y he.vy with ⟨z, hyz, heq⟩ | ⟨z, w, hyz, hw, heq⟩
      · have := dfn_valid_offspring (dfnv := dfnv) y z hyz
        omega
      · obtain ⟨a, ha, hnot⟩ := hw
        have hz := root_reaches_descendant g origin_gvalid dfstree tree_valid sub dfn dfnv low
          (nocross := nocross) (low_valid := low_valid) y z he.vy hyz
        have hw := reachable_step_reachable _ z w hz ⟨a, ha⟩
        rcases nocross z w hz hw ⟨a, ha⟩ with hzw | hwz
        · have := dfn_valid_offspring (dfnv := dfnv) y z hyz
          have := dfn_valid_offspring (dfnv := dfnv) z w hzw
          omega
        · have hxz := step_reachable_reachable x y z hxy hyz
          have hwx : offspring dfstree w x := by
            rcases offspring_one_reachable (gvalid := tree_valid) x w z hxz hwz with hwx | hxw
            · exact hwx
            · by_cases hew : x = w
              · subst w; exact ⟨0, rfl⟩
              · have := dfn_valid_offspring' (dfnv := dfnv) x w hew hxw
                omega
          have hyz' := sub_reachable_without dfstree g (g_valid1 := tree_valid) sub e y z
            (reachable_without_step_offspring1 (gvalid := tree_valid) e x y z he hyz)
          have hwx' := sub_reachable_without dfstree g (g_valid1 := tree_valid) sub e w x
            (reachable_without_step_offspring2 (gvalid := tree_valid) e x y w he hwx)
          have hne : a ≠ e := fun heq => hnot (heq.symm ▸ step_evalid dfstree e x y he)
          have hzw' : reachable_without g e z w := step_without_rt e z w ⟨a, ha, Ne.symm hne⟩
          apply hb x y (sub x y e he)
          exact reachable_without_sym (g := g) e y x
            ((rt2_trans_ins V (step_without g e)).trans _ _ _ hyz'
              ((rt2_trans_ins V (step_without g e)).trans _ _ _ hzw' hwx'))
  · intro hlt a b hab
    have hun := father_unreachable g origin_gvalid dfstree tree_valid sub dfn dfnv low
      (nocross := nocross) (low_valid := low_valid) x y e hlt he
    rcases GraphLib.step_aux_unique_undirected g e a b x y origin_gvalid hab (sub x y e he) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h => hun (reachable_without_sym (g := g) _ _ _ h)
    · exact hun

omit nocross low_valid in
theorem tree_path_safe (u v : V) (e : E) (h : reachable dfstree u v) (hn : ¬evalid dfstree e) :
    reachable_without g e u v := by
  induction h using clos_refl_trans_induction_n1 with
  | hrefl u => exact ⟨0, rfl⟩
  | hstep u w v _ hs ih =>
      obtain ⟨a, ha⟩ := hs
      apply clos_refl_trans_snoc ih
      exact ⟨a, sub w v a ha, fun heq => hn (heq.symm ▸ step_evalid dfstree a w v ha)⟩

omit origin_gvalid tree_valid sub dfnv nocross low_valid in
def reachable_edge (u : V) (e : E) : Prop := ∃ x y, step_aux g e x y ∧ reachable g u x

omit nocross low_valid in
theorem tarjan_trivial (e : E) (he : reachable_edge g dfstree.theroot e)
    (hv : reachable_visited g dfstree) (hn : ¬evalid dfstree e) : ¬is_bridge g e := by
  obtain ⟨x, y, hxy, hr⟩ := he
  intro hb
  apply hb x y hxy
  have hx := tree_path_safe g origin_gvalid dfstree tree_valid sub dfn dfnv _ x e
    (root_is_root dfstree x tree_valid (hv x hr)) hn
  have hy := tree_path_safe g origin_gvalid dfstree tree_valid sub dfn dfnv _ y e
    (root_is_root dfstree y tree_valid (hv y (reachable_step_reachable _ x y hr ⟨e, hxy⟩))) hn
  exact (rt2_trans_ins V (step_without g e)).trans _ _ _ (reachable_without_sym (g := g) e _ _ hx) hy

end TARJAN
end GraphLib.examples.tarjan
