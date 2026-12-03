import GraphLib.subgraph.subgraph
import GraphLib.undirected.undirected_basic
import GraphLib.reachable.Zweight
import ListLib.General.Length
import MaxMinLib.Interface

namespace GraphLib.undirected.tree
open AUXLib
universe u v w p

@[graph_infer_index] class Tree (G : Type u) (V : Type v) (E : Type w) [pg : Graph G V E]
    [gv : GValid G] (P : Type p) [path : Path G V E P] where
  tree : G -> Prop
  tree_connected : ∀ g, tree g -> connected g
  tree_no_curcuit : ∀ g, tree g -> ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x
  tree_decide : ∀ g, connected g ->
    (¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x) -> tree g

@[match_pattern] abbrev Build_Tree (G : Type u) (V : Type v) (E : Type w)
    (pg : Graph G V E) (gv : GValid G) (P : Type p) (path : Path G V E P) :=
  @Tree.mk G V E pg gv P path

section Projections
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  {P : Type p} [path : Path G V E P] [tr : Tree G V E P]
abbrev tree := @Tree.tree G V E pg gv P path tr
abbrev tree_connected := @Tree.tree_connected G V E pg gv P path tr
abbrev tree_no_curcuit := @Tree.tree_no_curcuit G V E pg gv P path tr
abbrev tree_decide := @Tree.tree_decide G V E pg gv P path tr
end Projections

section AddLeaf
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [undirectedgraph : UndirectedGraph G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P]

omit undirectedgraph step_aux_unique_undirected emptypath singlepath concatpath destruct1npath in
theorem addEdge_tree_connected (g1 g2 : G) {g_valid1 : gvalid g1} {u v : V} {e : E}
    {Hu : vvalid g1 u} (Hadd : addEdge g1 g2 u v e) (ht : tree (P := P) g1) : connected g2 := by
  have old (x y : V) (hx : vvalid g1 x) (hy : vvalid g1 y) : reachable g2 x y :=
    sub_reachable g1 g2 (g_valid1 := g_valid1) (addEdge_subgraph g1 g2 u v e Hadd)
      x y (tree_connected g1 ht x y hx hy)
  have huv : step g2 u v := ⟨e, addEdge_new_step_uv g1 g2 u v e Hadd⟩
  have hvu : step g2 v u := ⟨e, (Hadd.addEdge_step_aux v u e).mpr
    (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩
  have toRoot (x : V) (hx : vvalid g2 x) : reachable g2 x u := by
    rcases (Hadd.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact old x u hx Hu
    · exact ⟨0, rfl⟩
    · exact step_rt g2 x u hvu
  have fromRoot (x : V) (hx : vvalid g2 x) : reachable g2 u x := by
    rcases (Hadd.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact old u x Hu hx
    · exact ⟨0, rfl⟩
    · exact step_rt g2 u x huv
  exact fun x y hx hy => reachable_trans x u y (toRoot x hx) (fromRoot y hy)

omit step_aux_unique_undirected in
theorem addEdge_tree_no_curcuit (g1 g2 : G) {u v : V} {e : E} {Hu : vvalid g1 u}
    {Hv : ¬vvalid g1 v} {He : ¬evalid g1 e} (Hadd : addEdge g1 g2 u v e)
    (ht : tree (P := P) g1) : ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g2 x es x := by
  rintro ⟨x, es, hn, hp⟩
  have he := addEdge_simple_cycle_not_in_new_edge g1 g2 u v e Hu Hv He Hadd x es hp
  exact tree_no_curcuit g1 ht ⟨x, es, hn,
    addEdge_valid_epath_new_to_old g1 g2 u v e Hadd x es x hp.1 he, hp.2⟩

omit step_aux_unique_undirected in
theorem addEdge_tree (g1 g2 : G) {g_valid1 : gvalid g1} {u v : V} {e : E}
    {Hu : vvalid g1 u} {Hv : ¬vvalid g1 v} {He : ¬evalid g1 e}
    (Hadd : addEdge g1 g2 u v e) (ht : tree (P := P) g1) : tree (P := P) g2 :=
  tree_decide g2 (addEdge_tree_connected g1 g2 (g_valid1 := g_valid1) (Hu := Hu) Hadd ht)
    (addEdge_tree_no_curcuit g1 g2 (Hu := Hu) (Hv := Hv) (He := He) Hadd ht)

theorem deleteLeaf_tree_connected (g1 g2 : G) {g_valid2 : gvalid g2} {u v : V} {e : E}
    {Hv : ¬vvalid g1 v} {He : ¬evalid g1 e} (Hadd : addEdge g1 g2 u v e)
    (ht : tree (P := P) g2) : connected g1 := by
  intro x y hx hy
  obtain ⟨es, hp⟩ := reachable_valid_epath (P := P) g2 x y (tree_connected g2 ht x y
    ((Hadd.addEdge_vvalid x).mpr (Or.inl hx)) ((Hadd.addEdge_vvalid y).mpr (Or.inl hy)))
  obtain ⟨qs, hq⟩ := valid_epath_simple_directed g2 (g_valid := g_valid2) x es y hp
  have he := addEdge_simple_epath_old_endpoints_not_in_new_edge g1 g2 u v e Hv He Hadd x qs y
    (fun h => Hv (h ▸ hx)) (fun h => Hv (h ▸ hy)) hq
  exact valid_epath_reachable g1 x qs y (addEdge_valid_epath_new_to_old g1 g2 u v e Hadd x qs y hq.1 he)

omit stepvalid undirectedgraph step_aux_unique_undirected in
theorem deleteLeaf_tree_no_curcuit (g1 g2 : G) {u v : V} {e : E}
    (Hadd : addEdge g1 g2 u v e) (ht : tree (P := P) g2) :
    ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g1 x es x := by
  rintro ⟨x, es, hn, hp⟩
  exact tree_no_curcuit g2 ht ⟨x, es, hn,
    addEdge_valid_epath_old_to_new g1 g2 u v e Hadd x es x hp.1, hp.2⟩

theorem deleteLeaf_tree (g1 g2 : G) {g_valid2 : gvalid g2} {u v : V} {e : E}
    {Hv : ¬vvalid g1 v} {He : ¬evalid g1 e} (Hadd : addEdge g1 g2 u v e)
    (ht : tree (P := P) g2) : tree (P := P) g1 :=
  tree_decide g1 (deleteLeaf_tree_connected g1 g2 (g_valid2 := g_valid2) (Hv := Hv) (He := He) Hadd ht)
    (deleteLeaf_tree_no_curcuit g1 g2 Hadd ht)
end AddLeaf

section Properties
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P] (g : G) {g_valid : gvalid g} {g_tree : tree (P := P) g}
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
include g_valid g_tree

omit g_valid step_aux_unique_undirected undirectedgraph emptypath concatpath destruct1npath in
theorem no_self_loop (u : V) (e : E) : ¬step_aux g e u u := by
  intro hs
  exact tree_no_curcuit g g_tree ⟨u, [e], List.cons_ne_nil _ _, valid_epath_single g u u e hs,
    List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩

omit g_valid step_aux_unique_undirected emptypath destruct1npath in
theorem no_multiple_edge (u v : V) (e1 e2 : E) (h1 : step_aux g e1 u v)
    (h2 : step_aux g e2 u v) : e1 = e2 := by
  apply Classical.byContradiction
  intro hn
  exact tree_no_curcuit g g_tree ⟨u, [e1, e2], List.cons_ne_nil _ _,
    valid_epath_cons g u e1 [e2] v u h1 (valid_epath_single g v u e2 (step_sym g e2 u v h2)),
    List.nodup_cons.mpr ⟨by simpa only [List.mem_singleton] using hn,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩

theorem tree_edge_is_bridge (u v : V) (e : E) (hs : step_aux g e u v) : ¬reachable_without g e u v := by
  intro hr
  obtain ⟨es, hp, hn⟩ := reachable_without_valid_epath (P := P) g u v e hr
  obtain ⟨qs, hq, hf⟩ := valid_epath_simple_Forall g
    (step_aux_unique_undirected := fun e a b c d => GraphLib.step_aux_unique_undirected g e a b c d g_valid)
    (fun a => a ≠ e) u es v hp (Forall.iff_forall_mem.mpr (fun a ha he => hn (he ▸ ha)))
  exact tree_no_curcuit g g_tree ⟨u, e :: qs.reverse, List.cons_ne_nil _ _,
    valid_epath_cons g u e qs.reverse v u hs (valid_epath_rev g u qs v hq.1),
    List.nodup_cons.mpr ⟨fun hm => hf.mem (List.mem_reverse.mp hm) rfl, (List.reverse_perm qs).nodup_iff.mpr hq.2⟩⟩

omit g_valid step_aux_unique_undirected undirectedgraph emptypath singlepath concatpath destruct1npath in
private theorem simple_cycle_nil (x : V) (es : List E) (hp : SEP g x es x) : es = [] := by
  apply Classical.byContradiction
  exact fun hn => tree_no_curcuit g g_tree ⟨x, es, hn, hp⟩

theorem tree_one_simple_epath (u v : V) (p1 p2 : List E) (h1 : SEP g u p1 v)
    (h2 : SEP g u p2 v) : p1 = p2 := by
  induction p1 generalizing u v p2 with
  | nil =>
    have he := valid_epath_nil_inv g u v h1.1
    subst u
    exact (simple_cycle_nil g (g_tree := g_tree) v p2 h2).symm
  | cons e qs ih =>
    obtain ⟨z, hs, hq⟩ := valid_epath_cons_inv g u e qs v h1.1
    have hn := List.nodup_cons.mp h1.2
    have he : e ∈ p2 := by
      apply Classical.byContradiction
      intro he
      apply tree_edge_is_bridge g (g_valid := g_valid) (g_tree := g_tree) u z e hs
      exact valid_epath_reachable_without g u z (p2 ++ qs.reverse) e
        (valid_epath_app g u p2 v qs.reverse z h2.1 (valid_epath_rev g z qs v hq))
        (by simpa only [List.mem_append, List.mem_reverse, not_or] using And.intro he hn.1)
    obtain ⟨a, b, rfl⟩ := List.append_of_mem he
    obtain ⟨x, ha, hr⟩ := valid_epath_app_inv g u a (e :: b) v h2.1
    obtain ⟨y, ht, hb⟩ := valid_epath_cons_inv g x e b v hr
    have hd := List.nodup_append.mp h2.2
    rcases GraphLib.step_aux_unique_undirected g e u z x y g_valid hs ht with ⟨hux, hzy⟩ | ⟨huy, hxz⟩
    · subst x; subst y
      have heq := simple_cycle_nil g (g_tree := g_tree) u a ⟨ha, hd.1⟩
      subst a
      exact congrArg (e :: ·) (ih z v b ⟨hq, hn.2⟩ ⟨hb, (List.nodup_cons.mp hd.2.1).2⟩)
    · subst y; subst x
      have hne : e ∉ a := fun hm => hd.2.2 e hm e List.mem_cons_self rfl
      have hc : SEP g z (e :: a) z := ⟨valid_epath_cons g z e a u z ht ha,
        List.nodup_cons.mpr ⟨hne, hd.1⟩⟩
      exact (List.cons_ne_nil _ _ (simple_cycle_nil g (g_tree := g_tree) z (e :: a) hc)).elim

theorem tree_unique_simple_epath (u v : V) (hu : vvalid g u) (hv : vvalid g v) :
    ∃ es, SEP g u es v ∧ ∀ qs, SEP g u qs v -> es = qs := by
  obtain ⟨es, hp⟩ := reachable_valid_epath (P := P) g u v (tree_connected g g_tree u v hu hv)
  obtain ⟨qs, hq⟩ := valid_epath_simple_directed g (g_valid := g_valid) u es v hp
  exact ⟨qs, hq, fun rs hr => tree_one_simple_epath g (g_valid := g_valid) (g_tree := g_tree) u v qs rs hq hr⟩
end Properties

def is_leaf {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] (g : G) (v : V) : Prop :=
  ∃ u, (∃ e, step_aux g e u v) ∧ ∀ x, (∃ e, step_aux g e x v) -> u = x

private theorem nodup_subset_length {A : Type u} (xs ys : List A) (hn : xs.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (hsub List.mem_cons_self)
    have hnd := List.nodup_cons.mp hn
    have hs : xs ⊆ l ++ r := by
      intro x hx
      have hm := hsub (List.mem_cons_of_mem a hx)
      rcases List.mem_append.mp hm with hm | hm
      · exact List.mem_append.mpr (Or.inl hm)
      · rcases List.mem_cons.mp hm with he | hm
        · exact (hnd.1 (he ▸ hx)).elim
        · exact List.mem_append.mpr (Or.inr hm)
    have := ih (l ++ r) hnd.2 hs
    simp only [List.length_append, List.length_cons] at this ⊢
    omega

section Length
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E] [simplegraph : SimpleGraph G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath] (g : G)
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)

omit noemptyedge simplegraph in
theorem in_epath_evalid (u v : V) (es : List E) (e : E) (hp : EP g u es v) (hm : e ∈ es) : evalid g e := by
  induction es generalizing u with
  | nil => exact (List.not_mem_nil hm).elim
  | cons a es ih =>
    obtain ⟨x, hs, ht⟩ := valid_epath_cons_inv g u a es v hp
    rcases List.mem_cons.mp hm with rfl | hm
    · exact step_evalid g e u x hs
    · exact ih x ht hm

theorem simple_epath_length_bounded {g_valid : gvalid g} [fg : FiniteGraph G V E]
    (u v : V) (es : List E) (hp : SEP g u es v) : Zlength es ≤ edge_num g := by
  have hs : es ⊆ bijective_listE g := fun e hm => (bijective_edges g g_valid e).mpr
    (in_epath_evalid g u v es e hp.1 hm)
  have := nodup_subset_length es (bijective_listE g) hp.2 hs
  change (es.length : Int) ≤ ((bijective_listE g).length : Int)
  omega

theorem longest_simple_epath_exists {g_valid : gvalid g} [fg : FiniteGraph G V E]
    (hv : ∃ v, vvalid g v) :
    ∃ es, MaxMinLib.max_object_of_subset Int.le (fun es => ∃ u v, SEP g u es v) Zlength es := by
  obtain ⟨v, _⟩ := hv
  let Q : Int -> Prop := fun n => ∃ u v es, SEP g u es v ∧ Zlength es = n
  have hK : 0 ≤ edge_num g := Int.natCast_nonneg _
  obtain ⟨n, hn, _, hmax⟩ := MaxMinLib.max_n_in_range Q (edge_num g) hK
    ⟨0, ⟨Int.le_refl _, hK⟩, v, v, [], ⟨valid_epath_empty g v, List.nodup_nil⟩, rfl⟩
  obtain ⟨x, y, es, hp, he⟩ := hn
  refine ⟨es, ⟨x, y, hp⟩, ?_⟩
  rintro qs ⟨a, b, hq⟩
  rw [he]
  exact hmax (Zlength qs) ⟨Int.natCast_nonneg _, simple_epath_length_bounded g (g_valid := g_valid) a b qs hq⟩
    ⟨a, b, qs, hq, rfl⟩
end Length

section Parent
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P] (g : G) {g_valid : gvalid g} {g_tree : tree (P := P) g}
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
include g_valid g_tree

private theorem incident_last (r x y : V) (es : List E) (e : E) (hp : SEP g r es x)
    (hm : e ∈ es) (hs : step_aux g e y x) : ∃ qs, es = qs ++ [e] := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
  obtain ⟨m, _, hr⟩ := valid_epath_app_inv g r a (e :: b) x hp.1
  obtain ⟨z, ht, hb⟩ := valid_epath_cons_inv g m e b x hr
  have hn := (List.nodup_append.mp hp.2).2.1
  rcases GraphLib.step_aux_unique_undirected g e m z y x g_valid ht hs with ⟨_, hzx⟩ | ⟨hmx, hyz⟩
  · subst z
    have he := simple_cycle_nil g (g_tree := g_tree) x b ⟨hb, (List.nodup_cons.mp hn).2⟩
    subst b
    exact ⟨a, rfl⟩
  · subst m
    have hc := simple_cycle_nil g (g_tree := g_tree) x (e :: b) ⟨hr, hn⟩
    exact (List.cons_ne_nil _ _ hc).elim

omit g_valid g_tree step_aux_unique_undirected undirectedgraph emptypath singlepath concatpath destruct1npath tr in
def parent_edge_rel (r x : V) (e : E) : Prop :=
  ∃ es w, SEP g r (es ++ [e]) x ∧ step_aux g e w x

theorem path_to_endpoint_uses_incident_edge_last (r x y : V) (es : List E) (e : E)
    (hp : SEP g r es x) (hm : e ∈ es) (hs : step_aux g e y x) : ∃ qs, es = qs ++ [e] :=
  incident_last g (g_valid := g_valid) (g_tree := g_tree) r x y es e hp hm hs

theorem edge_of_vertex_exists (r x : V) (hr : vvalid g r) (hx : vvalid g x) (hn : x ≠ r) :
    ∃ e, parent_edge_rel (P := P) g r x e := by
  obtain ⟨es, hp, _⟩ := tree_unique_simple_epath g (g_valid := g_valid) (g_tree := g_tree) r x hr hx
  rcases valid_epath_inv_n1 g r es x hp.1 with ⟨he, _⟩ | ⟨qs, w, e, he, _, hs⟩
  · exact (hn he.symm).elim
  · exact ⟨e, qs, w, he ▸ hp, hs⟩

theorem parent_edge_rel_right_unique (r x : V) (e1 e2 : E)
    (h1 : parent_edge_rel (P := P) g r x e1) (h2 : parent_edge_rel (P := P) g r x e2) : e1 = e2 := by
  obtain ⟨p1, _, h1, _⟩ := h1
  obtain ⟨p2, _, h2, _⟩ := h2
  have he := tree_one_simple_epath g (g_valid := g_valid) (g_tree := g_tree) r x _ _ h1 h2
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_singleton] at hl
  exact List.singleton_inj.mp (List.append_inj he (by omega)).2

omit g_tree tr undirectedgraph in
theorem parent_edge_prefix_simple (r x y : V) (es : List E) (e : E)
    (hp : SEP g r (es ++ [e]) y) (hs : step_aux g e x y) : SEP g r es x := by
  obtain ⟨z, hz, ht⟩ := valid_epath_snoc_inv g r es e y hp.1
  have he : z = x := by
    rcases GraphLib.step_aux_unique_undirected g e z y x y g_valid ht hs with h | h
    · exact h.1
    · exact h.1.trans h.2.symm
  exact ⟨he ▸ hz, (List.nodup_append.mp hp.2).1⟩

theorem parent_edge_rel_left_unique (r x y : V) (e : E)
    (hx : parent_edge_rel (P := P) g r x e) (hy : parent_edge_rel (P := P) g r y e) : x = y := by
  obtain ⟨px, wx, hpx, hsx⟩ := hx
  obtain ⟨py, wy, hpy, hsy⟩ := hy
  rcases GraphLib.step_aux_unique_undirected g e wx x wy y g_valid hsx hsy with h | ⟨hwy, hwx⟩
  · exact h.2
  · subst wx; subst wy
    have hpre := parent_edge_prefix_simple g (g_valid := g_valid) r x y py e hpy hsy
    have he := tree_one_simple_epath g (g_valid := g_valid) (g_tree := g_tree) r x _ _ hpx hpre
    have hd := List.nodup_append.mp hpy.2
    exact (hd.2.2 e (he ▸ List.mem_append.mpr (Or.inr List.mem_cons_self)) e List.mem_cons_self rfl).elim

theorem parent_edge_rel_of_vertex_in_list (r : V) (xs : List V) (es : List E) (x : V) (e : E)
    (hf : Forall2 (parent_edge_rel (P := P) g r) xs es) (hx : x ∈ xs)
    (hr : parent_edge_rel (P := P) g r x e) : e ∈ es := by
  induction hf with
  | nil => exact (List.not_mem_nil hx).elim
  | @cons a b xs es hab _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · have he := parent_edge_rel_right_unique g (g_valid := g_valid) (g_tree := g_tree) r x e b hr hab
      exact List.mem_cons.mpr (Or.inl he)
    · exact List.mem_cons.mpr (Or.inr (ih hx))

omit g_valid g_tree tr step_aux_unique_undirected undirectedgraph emptypath singlepath concatpath destruct1npath in
theorem parent_edge_rel_of_edge_in_list (r : V) (xs : List V) (es : List E) (e : E)
    (hf : Forall2 (parent_edge_rel (P := P) g r) xs es) (he : e ∈ es) :
    ∃ x, x ∈ xs ∧ parent_edge_rel (P := P) g r x e := by
  induction hf with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a b xs es hab _ ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨a, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hr⟩ := ih he
      exact ⟨x, List.mem_cons.mpr (Or.inr hx), hr⟩
theorem parent_edges_for_vertices (r : V) (xs : List V) (hr : vvalid g r)
    (hn : (r :: xs).Nodup) (hv : ∀ x, x ∈ xs -> vvalid g x) :
    ∃ es, Forall2 (parent_edge_rel (P := P) g r) xs es ∧ es.Nodup ∧ Zlength es = Zlength xs := by
  induction xs with
  | nil => exact ⟨[], .nil, List.nodup_nil, rfl⟩
  | cons x xs ih =>
    have hd := List.nodup_cons.mp hn
    have ht := List.nodup_cons.mp hd.2
    obtain ⟨e, he⟩ := edge_of_vertex_exists g (g_valid := g_valid) (g_tree := g_tree) r x hr
      (hv x List.mem_cons_self) (fun hx => hd.1 (List.mem_cons.mpr (Or.inl hx.symm)))
    obtain ⟨es, hf, hne, hl⟩ := ih (List.nodup_cons.mpr
      ⟨fun hm => hd.1 (List.mem_cons.mpr (Or.inr hm)), ht.2⟩)
      (fun y hy => hv y (List.mem_cons.mpr (Or.inr hy)))
    refine ⟨e :: es, .cons he hf, List.nodup_cons.mpr ⟨?_, hne⟩, ?_⟩
    · intro hm
      obtain ⟨y, hy, he'⟩ := parent_edge_rel_of_edge_in_list g r xs es e hf hm
      have heq := parent_edge_rel_left_unique g (g_valid := g_valid) (g_tree := g_tree) r x y e he he'
      exact ht.1 (heq.symm ▸ hy)
    · simp only [Zlength_cons, hl]
end Parent

section FiniteTrees
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  [simplegraph : SimpleGraph G V E] {P : Type p} [path : Path G V E P]
  [emptypath : EmptyPath G V E P path] [singlepath : SinglePath G V E P path]
  [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P] (g : G) {g_valid : gvalid g} {g_tree : tree (P := P) g}
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
include g_valid g_tree

theorem at_least_one_leaf [fg : FiniteGraph G V E] (he : ∃ e, evalid g e) : ∃ v, is_leaf g v := by
  obtain ⟨a, ha⟩ := he
  obtain ⟨x0, y0, hs0⟩ := no_empty_edge g a g_valid ha
  obtain ⟨es, ⟨u, v, hp⟩, hmax⟩ := longest_simple_epath_exists (P := P) g (g_valid := g_valid)
    ⟨x0, step_vvalid1 g a x0 y0 hs0⟩
  have hn : es ≠ [] := by
    intro he
    have hle := hmax [a] ⟨x0, y0, valid_epath_single g x0 y0 a hs0,
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
    subst es
    change (1 : Int) ≤ 0 at hle
    omega
  rcases valid_epath_inv_n1 g u es v hp.1 with ⟨_, he⟩ | ⟨qs, w, e, he, _, hs⟩
  · exact (hn he).elim
  · subst es
    refine ⟨v, w, ⟨e, hs⟩, ?_⟩
    rintro x ⟨a, ha⟩
    have hea : a = e := by
      by_cases hm : a ∈ qs ++ [e]
      · obtain ⟨rs, he⟩ := incident_last g (g_valid := g_valid) (g_tree := g_tree) u v x _ a hp hm ha
        have hl := congrArg List.length he
        simp only [List.length_append, List.length_singleton] at hl
        exact (List.singleton_inj.mp (List.append_inj he (by omega)).2).symm
      · have hnew : SEP g u ((qs ++ [e]) ++ [a]) x :=
          ⟨valid_epath_snoc g u (qs ++ [e]) v x a hp.1 (step_sym g a x v ha),
            List.nodup_append.mpr ⟨hp.2, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩,
              fun b hb c hc he => hm ((List.mem_singleton.mp hc ▸ he) ▸ hb)⟩⟩
        have hle := hmax _ ⟨u, x, hnew⟩
        change Zlength ((qs ++ [e]) ++ [a]) ≤ Zlength (qs ++ [e]) at hle
        simp only [Zlength_app, Zlength_cons, Zlength_nil] at hle
        omega
    subst a
    rcases GraphLib.step_aux_unique_undirected g e w v x v g_valid hs ha with h | h
    · exact h.1
    · exact h.1.trans h.2.symm

omit simplegraph in
theorem edge_has_parent_vertex (r : V) (e : E) (hr : vvalid g r) (he : evalid g e) :
    ∃ x, x ≠ r ∧ vvalid g x ∧ parent_edge_rel (P := P) g r x e := by
  obtain ⟨u, v, hs⟩ := no_empty_edge g e g_valid he
  have hu := step_vvalid1 g e u v hs
  have hv := step_vvalid2 g e u v hs
  obtain ⟨pu, hpu, _⟩ := tree_unique_simple_epath g (g_valid := g_valid) (g_tree := g_tree) r u hr hu
  obtain ⟨pv, hpv, _⟩ := tree_unique_simple_epath g (g_valid := g_valid) (g_tree := g_tree) r v hr hv
  have witness (x y : V) (qs : List E) (hq : SEP g r qs x) (hm : e ∈ qs)
      (hs : step_aux g e y x) (hx : vvalid g x) :
      ∃ x, x ≠ r ∧ vvalid g x ∧ parent_edge_rel (P := P) g r x e := by
    obtain ⟨ps, heq⟩ := incident_last g (g_valid := g_valid) (g_tree := g_tree) r x y qs e hq hm hs
    refine ⟨x, ?_, hx, ps, y, heq ▸ hq, hs⟩
    intro hxr
    subst x
    exact List.not_mem_nil (simple_cycle_nil g (g_tree := g_tree) r qs hq ▸ hm)
  by_cases hmu : e ∈ pu
  · exact witness u v pu hpu hmu (step_sym g e u v hs) hu
  by_cases hmv : e ∈ pv
  · exact witness v u pv hpv hmv hs hv
  exact (tree_edge_is_bridge g (g_valid := g_valid) (g_tree := g_tree) u v e hs
    (valid_epath_reachable_without g u v (pu.reverse ++ pv) e
      (valid_epath_app g u pu.reverse r pv v (valid_epath_rev g r pu u hpu.1) hpv.1)
      (by simpa only [List.mem_append, List.mem_reverse, not_or] using And.intro hmu hmv))).elim

theorem tree_size_formula0 [fg : FiniteGraph G V E] (hpos : vertex_num g > 0) :
    vertex_num g - 1 = edge_num g := by
  have hv := bijective_vertices g g_valid
  have hn := bijective_listV_NoDup g g_valid
  change ∀ x, x ∈ bijective_listV g ↔ vvalid g x at hv
  change (bijective_listV g).Nodup at hn
  cases heq : bijective_listV g with
  | nil =>
    have : vertex_num g = 0 := by simp only [vertex_num, heq, Zlength_nil]
    omega
  | cons r xs =>
    rw [heq] at hv hn
    have hr := (hv r).mp List.mem_cons_self
    have hxs := fun x hx => (hv x).mp (List.mem_cons.mpr (Or.inr hx))
    obtain ⟨es, hf, hne, hl⟩ := parent_edges_for_vertices g (g_valid := g_valid) (g_tree := g_tree) r xs hr hn hxs
    have hs1 : es ⊆ bijective_listE g := by
      intro e hm
      obtain ⟨x, _, ps, w, _, hs⟩ := parent_edge_rel_of_edge_in_list g r xs es e hf hm
      exact (bijective_edges g g_valid e).mpr (step_evalid g e w x hs)
    have hs2 : bijective_listE g ⊆ es := by
      intro e hm
      obtain ⟨x, hxr, hx, hrel⟩ := edge_has_parent_vertex g (g_valid := g_valid) (g_tree := g_tree) r e hr
        ((bijective_edges g g_valid e).mp hm)
      have hxmem := (hv x).mpr hx
      have hxin : x ∈ xs := (List.mem_cons.mp hxmem).resolve_left hxr
      exact parent_edge_rel_of_vertex_in_list g (g_valid := g_valid) (g_tree := g_tree) r xs es x e hf hxin hrel
    have hle := nodup_subset_length es (bijective_listE g) hne hs1
    have hge := nodup_subset_length (bijective_listE g) es (bijective_listE_NoDup g g_valid) hs2
    change (es.length : Int) = (xs.length : Int) at hl
    simp only [vertex_num, edge_num, heq, Zlength_cons]
    change (xs.length : Int) + 1 - 1 = ((bijective_listE g).length : Int)
    omega
end FiniteTrees

section MST
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [noemptyedge : NoEmptyEdge G V E] [step_aux_unique_undirected : StepUniqueUndirected G V E]
  [undirectedgraph : UndirectedGraph G V E] [elistbijective : EListBijective G V E]
  {P : Type p} [path : Path G V E P] [tr : Tree G V E P] (r : G)
open MaxMinLib

omit noemptyedge step_aux_unique_undirected undirectedgraph path tr in
def total_weight [ew : EdgeWeight G E] : G -> Option Int :=
  fun g => List.foldr Z_op_plus (some 0) ((bijective_listE g).map (weight r))

omit noemptyedge step_aux_unique_undirected undirectedgraph in
def is_mst [ew : EdgeWeight G E] : G -> Prop :=
  fun g => min_object_of_subset Z_op_le
    (fun g => gvalid g ∧ tree (P := P) g ∧ subgraph_vertex_eq g r) (total_weight r) g

omit noemptyedge step_aux_unique_undirected undirectedgraph in
theorem is_mst_legal [ew : EdgeWeight G E] (y : G) (h : is_mst (P := P) r y) :
    gvalid y ∧ tree (P := P) y ∧ subgraph_vertex_eq y r := h.1

theorem mst_edge_step {r_valid : gvalid r} [ew : EdgeWeight G E] (y : G) (u v : V) (e : E)
    (hm : is_mst (P := P) r y) (he : evalid y e) (hs : step_aux r e u v) : step_aux y e u v := by
  obtain ⟨hy, _, hsub⟩ := is_mst_legal r y hm
  obtain ⟨x, z, ht⟩ := no_empty_edge y e hy he
  have hs' := hsub.subgraph_step_aux x z e ht
  rcases GraphLib.step_aux_unique_undirected r e u v x z r_valid hs hs' with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact hu.symm ▸ hv.symm ▸ ht
  · exact hu.symm ▸ hv ▸ step_sym y e x z ht
end MST

section TreeOperation
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  [simplegraph : SimpleGraph G V E] [addLeafExist : GraphLib.addLeafExist G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P] (g : G) {g_valid : gvalid g} {g_tree : tree (P := P) g}
include addLeafExist g_valid g_tree
theorem tree_size_formula [fg : FiniteGraph G V E] (hpos : vertex_num g > 0) :
    vertex_num g - 1 = edge_num g := tree_size_formula0 g (g_valid := g_valid) (g_tree := g_tree) hpos
end TreeOperation

section Spanning
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  [elistbijective : EListBijective G V E] {P : Type p} [path : Path G V E P]
  [emptypath : EmptyPath G V E P path] [singlepath : SinglePath G V E P path]
  [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath]
  [tr : Tree G V E P] (g : G) {g_valid : gvalid g} {g_connected : connected g}
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
open MaxMinLib

omit stepvalid noemptyedge step_aux_unique_undirected undirectedgraph elistbijective path
  emptypath singlepath concatpath destruct1npath tr in
def connected_subgraph_eq (h : G) : Prop := gvalid h ∧ connected h ∧ subgraph_vertex_eq h g

omit stepvalid noemptyedge step_aux_unique_undirected undirectedgraph elistbijective path
  emptypath singlepath concatpath destruct1npath tr in
include g_valid g_connected in
theorem connected_subgraph_eq_refl : connected_subgraph_eq g g :=
  ⟨g_valid, g_connected, ⟨fun _ => Iff.rfl, fun _ _ _ h => h⟩⟩

omit step_aux_unique_undirected undirectedgraph path emptypath singlepath concatpath destruct1npath tr in
include g_valid in
theorem connected_subgraph_eq_edge_num_lt_bounded (h : G) (hh : connected_subgraph_eq g h) :
    edge_num h ≤ edge_num g := by
  have hsub : bijective_listE h ⊆ bijective_listE g := by
    intro e he
    have hv := (bijective_edges h hh.1 e).mp he
    have hg := sub_evalid h g (g_valid1 := hh.1) hh.2.2.subgraph_step_aux e hv
    exact (bijective_edges g g_valid e).mpr hg
  have := nodup_subset_length _ _ (bijective_listE_NoDup h hh.1) hsub
  change (bijective_listE h).length ≤ (bijective_listE g).length at this
  change ((bijective_listE h).length : Int) ≤ ((bijective_listE g).length : Int)
  omega

omit stepvalid noemptyedge step_aux_unique_undirected undirectedgraph path emptypath singlepath concatpath destruct1npath tr in
theorem connected_subgraph_eq_edge_num_gt_bounded (h : G) (_hh : connected_subgraph_eq g h) :
    edge_num h ≥ 0 := Int.natCast_nonneg _

omit step_aux_unique_undirected undirectedgraph path emptypath singlepath concatpath destruct1npath tr in
include g_valid g_connected in
theorem connected_subgraph_eq_exist :
    ∃ h, min_object_of_subset Int.le (connected_subgraph_eq g) edge_num h := by
  let Q : Int -> Prop := fun n => ∃ h, connected_subgraph_eq g h ∧ edge_num h = n
  have hK : 0 ≤ edge_num g := Int.natCast_nonneg _
  obtain ⟨n, ⟨h, hh, he⟩, _, hmin⟩ := min_n_in_range Q (edge_num g) hK
    ⟨edge_num g, ⟨hK, Int.le_refl _⟩, g,
      connected_subgraph_eq_refl g (g_valid := g_valid) (g_connected := g_connected), rfl⟩
  refine ⟨h, hh, ?_⟩
  intro k hk
  rw [he]
  exact hmin (edge_num k) ⟨Int.natCast_nonneg _,
    connected_subgraph_eq_edge_num_lt_bounded g (g_valid := g_valid) k hk⟩ ⟨k, hk, rfl⟩

include g_valid g_connected in
theorem spanningtree_exist [addEdgeExist : GraphLib.addEdgeExist G V E] :
    ∃ h, gvalid h ∧ tree (P := P) h ∧ subgraph_vertex_eq h g := by
  obtain ⟨h, ⟨hh, hc, hsub⟩, hmin⟩ := connected_subgraph_eq_exist g
    (g_valid := g_valid) (g_connected := g_connected)
  refine ⟨h, hh, tree_decide h hc ?_, hsub⟩
  rintro ⟨u, es, hn, hp⟩
  cases es with
  | nil => exact hn rfl
  | cons e ps =>
    obtain ⟨v, hs, hps⟩ := valid_epath_cons_inv h u e ps u hp.1
    have hnot := (List.nodup_cons.mp hp.2).1
    obtain ⟨i, hi, hadd, hu, hv, he⟩ := addEdge_valid_inv h u v e hh
      (step_vvalid1 h e u v hs) (step_vvalid2 h e u v hs) (step_evalid h e u v hs) hs
    have back : EP i v ps u := addEdge_valid_epath_new_to_old i h u v e hadd v ps u hps hnot
    have simStep (x y : V) (hxy : step h x y) : reachable i x y := by
      obtain ⟨a, ha⟩ := hxy
      by_cases hae : a = e
      · subst a
        rcases GraphLib.step_aux_unique_undirected h e x y u v hh ha hs with ⟨hxu, hyv⟩ | ⟨hxv, huy⟩
        · exact hxu.symm ▸ hyv.symm ▸ valid_epath_reachable i u ps.reverse v (valid_epath_rev i v ps u back)
        · exact hxv.symm ▸ huy ▸ valid_epath_reachable i v ps u back
      · exact step_rt i x y ⟨a, addEdge_new_step_aux i h u v e hadd x y a ha hae⟩
    have simReach (x y : V) (hr : reachable h x y) : reachable i x y := by
      induction hr using clos_refl_trans_induction_1n with
      | hrefl x => exact ⟨0, rfl⟩
      | hstep x y z hs _ ih => exact reachable_trans x y z (simStep x y hs) ih
    have hlegal : connected_subgraph_eq g i := by
      refine ⟨hi, ?_, ⟨?_, ?_⟩⟩
      · intro x y hx hy
        exact simReach x y (hc x y ((hadd.addEdge_vvalid x).mpr (Or.inl hx))
          ((hadd.addEdge_vvalid y).mpr (Or.inl hy)))
      · intro x
        constructor
        · intro hx
          exact (hsub.subgraph_vertex x).mp ((hadd.addEdge_vvalid x).mpr (Or.inl hx))
        · intro hx
          rcases (hadd.addEdge_vvalid x).mp ((hsub.subgraph_vertex x).mpr hx) with hx | rfl | rfl
          · exact hx
          · exact hu
          · exact hv
      · exact fun x y a hs => hsub.subgraph_step_aux x y a (addEdge_subgraph i h u v e hadd x y a hs)
    have hperm := addEdge_elist_permutation i h u v e he hadd (bijective_listE i) (bijective_listE h)
      (bijective_listE_NoDup i hi) (bijective_edges i hi) (bijective_listE_NoDup h hh) (bijective_edges h hh)
    have hl := hperm.length_eq
    have hm := hmin i hlegal
    change ((bijective_listE h).length : Int) ≤ ((bijective_listE i).length : Int) at hm
    simp only [List.length_cons] at hl
    omega

include g_valid g_connected in
theorem connected_have_mst [addEdgeExist : GraphLib.addEdgeExist G V E] [ew : EdgeWeight G E] :
    ∃ h, is_mst (P := P) g h := by
  let sum : List E -> Option Int := fun es => es.foldr (fun e z => Z_op_plus (weight g e) z) (some 0)
  let legal : G -> Prop := fun h => gvalid h ∧ tree (P := P) h ∧ subgraph_vertex_eq h g
  have sumPerm (xs ys : List E) (hp : xs.Perm ys) : sum xs = sum ys := by
    apply hp.foldr_eq'
    intro x _ y _ z
    rw [Z_op_plus_assoc, Z_op_plus_comm (weight g y), ← Z_op_plus_assoc]
  have legalEdges (h : G) (hh : legal h) : bijective_listE h ⊆ bijective_listE g := by
    intro e he
    exact (bijective_edges g g_valid e).mpr (sub_evalid h g (g_valid1 := hh.1)
      hh.2.2.subgraph_step_aux e ((bijective_edges h hh.1 e).mp he))
  obtain ⟨sets, _, complete⟩ := ListLib.Nodup_all_sublists (bijective_listE g) (bijective_listE_NoDup g g_valid)
  let represented : List E -> Prop := fun es => es ∈ sets ∧ ∃ h, legal h ∧ es.Perm (bijective_listE h)
  obtain ⟨h0, hh0⟩ := spanningtree_exist (P := P) g (g_valid := g_valid) (g_connected := g_connected)
  obtain ⟨l0, hl0, hp0⟩ := complete (bijective_listE h0) (bijective_listE_NoDup h0 hh0.1) (legalEdges h0 hh0)
  obtain ⟨lm, ⟨_, hm, hhm, hpm⟩, hmin⟩ := Z_op_finite_min sum represented sets l0 hl0
    ⟨hl0, h0, hh0, hp0⟩ (fun _ h => h.1)
  refine ⟨hm, hhm, ?_⟩
  intro h hh
  obtain ⟨lh, hlh, hph⟩ := complete (bijective_listE h) (bijective_listE_NoDup h hh.1) (legalEdges h hh)
  have hle := hmin lh ⟨hlh, h, hh, hph⟩
  rw [sumPerm lm _ hpm, sumPerm lh _ hph] at hle
  simpa only [total_weight, List.foldr_map, sum, Function.comp_def] using hle
end Spanning

end GraphLib.undirected.tree
