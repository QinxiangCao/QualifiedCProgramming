import GraphLib.examples.prim

namespace GraphLib.examples.kruskal
open AUXLib MaxMinLib GraphLib.undirected.tree GraphLib.undirected.undirected_basic
open GraphLib.examples.prim GraphLib.LeanSupport
universe u v w p

section kruskal
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  [finitegraph : FiniteGraph G V E] [simplegraph : SimpleGraph G V E]
  [addEdgeExist : GraphLib.addEdgeExist G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath] [tr : Tree G V E P]

local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
local notation "MST" => is_mst (P := P)

omit stepvalid noemptyedge step_aux_unique_undirected undirectedgraph finitegraph simplegraph addEdgeExist tr in
theorem addEdge0_epath_new_to_old (g h : G) (u v x y : V) (e : E) (p : List E)
    (hadd : addEdge g h u v e) (hp : EP h x p y) (hn : e ∉ p) : EP g x p y :=
  addEdge2_valid_epath_new_to_old g h u v e hadd p x y hp hn

variable (r : G) {r_valid : gvalid r} [ew : EdgeWeight G E]
include r_valid

theorem kruskal_step (g1 g2 : G) (u v : V) (e : E)
    (h : gvalid g1 ∧ (∀ u, ¬∃ p, SEP g1 u p u ∧ p ≠ []) ∧ ∃ y1, MST r y1 ∧ subgraph2 g1 y1)
    (hrstep : step_aux r e u v) (hadd : addEdge g1 g2 u v e)
    (hmin : min_object_of_subset Z_op_le
      (fun a => ∀ x y, step_aux r a x y -> ¬reachable g1 x y) (weight r) e) :
    (∀ u, ¬∃ p, SEP g2 u p u ∧ p ≠ []) ∧ ∃ y2, MST r y2 ∧ subgraph2 g2 y2 := by
  classical
  obtain ⟨hg1, hnocircuit, y1, hmst, hsub⟩ := h
  have hlegal := hmst.1
  have hsubr := hlegal.2.2
  have hstep2r (z w : V) (b : E) (hb : step_aux g2 b z w) : step_aux r b z w := by
    rcases (hadd.addEdge_step_aux z w b).mp hb with hb | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hsubr.subgraph_step_aux z w b (hsub.subgraph2_step_aux z w b hb)
    · exact hrstep
    · exact step_sym r _ _ _ hrstep
  refine ⟨?_, ?_⟩
  · rintro z ⟨p, hp, hpn⟩
    by_cases hep : e ∈ p
    · obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hep
      obtain ⟨x, hpre, hrest⟩ := valid_epath_app_inv g2 z p1 (e :: p2) z hp.1
      obtain ⟨y, hxy, hpost⟩ := valid_epath_cons_inv g2 x e p2 z hrest
      have hn := ListLib.Nodup_split_constructors p1 p2 e hp.2
      apply hmin.1 x y (hstep2r x y e hxy)
      exact valid_epath_reachable g1 x (p1.reverse ++ p2.reverse) y
        (valid_epath_app g1 x p1.reverse z p2.reverse y
          (valid_epath_rev g1 z p1 x (addEdge0_epath_new_to_old g1 g2 u v z x e p1 hadd hpre hn.1))
          (valid_epath_rev g1 y p2 z (addEdge0_epath_new_to_old g1 g2 u v y z e p2 hadd hpost hn.2)))
    · exact hnocircuit z ⟨p, ⟨addEdge0_epath_new_to_old g1 g2 u v z z e p hadd hp.1 hep, hp.2⟩, hpn⟩
  · have huy1 := (hsubr.subgraph_vertex u).mpr (step_vvalid1 r e u v hrstep)
    have hvy1 := (hsubr.subgraph_vertex v).mpr (step_vvalid2 r e u v hrstep)
    have intoOld (z : V) (hz : vvalid g2 z) : vvalid y1 z := by
      rcases (hadd.addEdge_vvalid z).mp hz with hz | rfl | rfl
      · exact hsub.subgraph2_vertex z hz
      · exact huy1
      · exact hvy1
    by_cases he : evalid y1 e
    · refine ⟨y1, hmst, ⟨intoOld, ?_⟩⟩
      intro z w b hb
      rcases (hadd.addEdge_step_aux z w b).mp hb with hb | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hsub.subgraph2_step_aux z w b hb
      · exact mst_edge_step r (r_valid := r_valid) y1 _ _ _ hmst he hrstep
      · exact step_sym y1 _ _ _ (mst_edge_step r (r_valid := r_valid) y1 _ _ _ hmst he hrstep)
    · obtain ⟨h, hh, hadd2⟩ := addEdge_valid y1 u v e hlegal.1 huy1 hvy1 he
      obtain ⟨p, hp, hep, _⟩ := tree_addEdge_have_circuit y1 h u v e
        hlegal.1 hlegal.2.1 huy1 hvy1 he hadd2
      obtain ⟨q, hq, hqmem⟩ := addEdge2_cycle_without_new_edge_simple y1 h (g_valid2 := hh) u v e he hadd2 u p hp hep
      obtain ⟨x, y, a, hx, hy, hay1, haq⟩ := valid_epath_cross (reachable g1 u) y1 u v q
        ⟨0, rfl⟩ (hmin.1 u v hrstep) hq.1
      have hap := ((hqmem a).mp haq).1
      have hne := ((hqmem a).mp haq).2
      have ha := addEdge2_old_step y1 h u v e hadd2 x y a hay1
      obtain ⟨i, hi, hremove, hix, hiy, hain⟩ := addEdge_valid_inv h x y a hh
        (step_vvalid1 h a x y ha) (step_vvalid2 h a x y ha) (step_evalid h a x y ha) ha
      have hvertex (z : V) : vvalid i z ↔ vvalid y1 z :=
        (addEdge2_vvalid_iff i h x y a hix hiy hremove z).symm.trans
          (addEdge2_vvalid_iff y1 h u v e huy1 hvy1 hadd2 z)
      have hstepR (z w : V) (b : E) (hb : step_aux i b z w) : step_aux r b z w := by
        have hbh := addEdge2_old_step i h x y a hremove z w b hb
        rcases (hadd2.addEdge_step_aux z w b).mp hbh with hb | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hsubr.subgraph_step_aux z w b hb
        · exact hrstep
        · exact step_sym r _ _ _ hrstep
      have hcross : ∀ z w, step_aux r a z w -> ¬reachable g1 z w := by
        intro z w hzw hr
        rcases GraphLib.step_aux_unique_undirected r a x y z w r_valid
          (hsubr.subgraph_step_aux x y a hay1) hzw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy (reachable_trans _ _ _ hx hr)
        · exact hy (reachable_trans _ _ _ hx (reachable_sym (g := g1) _ _ hr))
      have hweight : Z_op_le (total_weight r i) (total_weight r y1) := by
        have haddperm := addEdge2_elist_permutation y1 h (g_valid1 := hlegal.1) (g_valid2 := hh) u v e he hadd2
        have hremoveperm := addEdge2_elist_permutation i h (g_valid1 := hi) (g_valid2 := hh) x y a hain hremove
        exact option_exchange_le (weight r) (bijective_listE y1) (bijective_listE i)
          (bijective_listE h) e a haddperm hremoveperm
          ((bijective_edges y1 hlegal.1 a).mpr (step_evalid y1 a x y hay1)) (hmin.2 a hcross)
      refine ⟨i, ⟨⟨hi, ?_, ⟨fun z => (hvertex z).trans (hsubr.subgraph_vertex z), hstepR⟩⟩,
        fun b hb => Z_op_le_trans _ _ _ hweight (hmst.2 b hb)⟩, ⟨?_, ?_⟩⟩
      · exact addEdge2_delete_circuit_tree y1 h i u v e x y a p hlegal.1 hh hlegal.2.1
          ⟨huy1, hvy1, he⟩ hadd2 hain hremove hp hep hap hne
      · exact fun z hz => (hvertex z).mpr (intoOld z hz)
      · intro z w b hb
        rcases (hadd.addEdge_step_aux z w b).mp hb with hb | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · have hby1 := hsub.subgraph2_step_aux z w b hb
          apply addEdge2_keep_step i h x y a hremove z w b (addEdge2_old_step y1 h u v e hadd2 z w b hby1)
          intro heq
          subst b
          exact hcross z w (hsubr.subgraph_step_aux z w a hby1) (step_rt g1 z w ⟨a, hb⟩)
        · exact addEdge2_keep_step i h x y a hremove _ _ _
            (addEdge2_new_step_uv y1 h _ _ _ hadd2) (Ne.symm hne)
        · exact addEdge2_keep_step i h x y a hremove _ _ _
            (addEdge2_new_step_vu y1 h _ _ _ hadd2) (Ne.symm hne)

end kruskal
end GraphLib.examples.kruskal
