import GraphLib.undirected.tree
import GraphLib.Lean.ExchangeWeight
import ListLib.General.Forall
import AUXLib.EqDec

namespace GraphLib.examples.prim
open AUXLib MaxMinLib GraphLib.undirected.tree GraphLib.LeanSupport
universe u v w p

section prim
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [stepvalid : StepValid G V E] [noemptyedge : NoEmptyEdge G V E]
  [step_aux_unique_undirected : StepUniqueUndirected G V E] [undirectedgraph : UndirectedGraph G V E]
  [elistbijective : EListBijective G V E] [addEdgeExist : GraphLib.addEdgeExist G V E]
  {P : Type p} [path : Path G V E P] [emptypath : EmptyPath G V E P path]
  [singlepath : SinglePath G V E P path] [concatpath : ConcatPath G V E P path]
  [destruct1npath : Destruct1nPath G V E P path emptypath singlepath concatpath] [tr : Tree G V E P]

local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
local notation "TR" => tree (P := P)
local notation "MST" => is_mst (P := P)

omit noemptyedge undirectedgraph elistbijective addEdgeExist in
theorem tree_addEdge_have_circuit (i h : G) (u v : V) (e : E)
    (hi : gvalid i) (ht : TR i) (hu : vvalid i u) (hv : vvalid i v) (he : ¬evalid i e)
    (hadd : addEdge i h u v e) : ∃ p, SEP h u p u ∧ e ∈ p ∧ p ≠ [] := by
  obtain ⟨p, hp⟩ := reachable_valid_epath i u v (tree_connected i ht u v hu hv)
  obtain ⟨q, hq, hn⟩ := valid_epath_simple i (step_aux_unique_undirected :=
    fun a x1 y1 x2 y2 => GraphLib.step_aux_unique_undirected i a x1 y1 x2 y2 hi) u p v hp
  have hnot := addEdge2_edge_not_in_old_path i e he q u v hq
  have hnd : (q ++ [e]).Nodup := (List.nodup_cons.mpr ⟨hnot, hn⟩).perm
    (show (e :: q).Perm (q ++ [e]) from List.perm_append_comm (l₁ := [e]) (l₂ := q))
  refine ⟨q ++ [e], ⟨?_, hnd⟩, by simp, by simp⟩
  exact valid_epath_snoc h u q v u e (addEdge2_valid_epath i h u v e hadd q u v hq)
    (addEdge2_new_step_vu i h u v e hadd)

omit stepvalid noemptyedge elistbijective addEdgeExist in
theorem addEdge2_replace_edge_connected (y1 h i : G) (u v : V) (e : E) (x y : V) (a : E) (p : List E)
    (_hy1 : gvalid y1) (hh : gvalid h) (ht : TR y1) (hu : vvalid y1 u) (hv : vvalid y1 v)
    (hadd : addEdge y1 h u v e) (ha : ¬evalid i a) (hi : addEdge i h x y a)
    (hp : SEP h u p u) (hin : a ∈ p) : connected i := by
  obtain ⟨alt, halt, _⟩ := addEdge2_cycle_without_new_edge_simple i h (g_valid2 := hh) x y a ha hi u p hp hin
  have liftStep : ∀ s t, step y1 s t -> reachable i s t := by
    rintro s t ⟨b, hs⟩
    have hsh := addEdge2_old_step y1 h u v e hadd s t b hs
    rcases (hi.addEdge_step_aux s t b).mp hsh with hold | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact step_rt i s t ⟨b, hold⟩
    · exact valid_epath_reachable i _ alt _ halt.1
    · exact valid_epath_reachable i _ alt.reverse _ (valid_epath_rev i _ alt _ halt.1)
  intro s t hs ht'
  have hs1 := (addEdge2_vvalid_iff y1 h u v e hu hv hadd s).mp ((hi.addEdge_vvalid s).mpr (Or.inl hs))
  have ht1 := (addEdge2_vvalid_iff y1 h u v e hu hv hadd t).mp ((hi.addEdge_vvalid t).mpr (Or.inl ht'))
  have hr := tree_connected y1 ht s t hs1 ht1
  clear hs ht' hs1 ht1
  change clos_refl_trans (step y1) s t at hr
  induction hr using clos_refl_trans_induction_1n with
  | hrefl z => exact ⟨0, rfl⟩
  | hstep s z t hsz _ ih => exact reachable_trans s z t (liftStep s z hsz) ih

omit noemptyedge elistbijective addEdgeExist in
theorem addEdge2_delete_circuit_no_circuit (y1 h i : G) (u v : V) (e : E) (x y : V) (a : E) (p : List E)
    (hy1 : gvalid y1) (hh : gvalid h) (ht : TR y1) (he : ¬evalid y1 e)
    (hadd : addEdge y1 h u v e) (ha : ¬evalid i a) (hi : addEdge i h x y a)
    (hp : SEP h u p u) (hep : e ∈ p) (hap : a ∈ p) (hne : a ≠ e) :
    ¬∃ z q, q ≠ [] ∧ SEP i z q z := by
  classical
  rintro ⟨z, q, hqne, hq, hqnd⟩
  have hqh : SEP h z q z := ⟨addEdge2_valid_epath i h x y a hi q z z hq, hqnd⟩
  by_cases heq : e ∈ q
  · obtain ⟨pold, hpold, hpmem⟩ := addEdge2_cycle_without_new_edge_simple y1 h
      (g_valid2 := hh) u v e he hadd u p hp hep
    obtain ⟨qold, hqold, hqmem⟩ := addEdge2_cycle_without_new_edge_simple y1 h
      (g_valid2 := hh) u v e he hadd z q hqh heq
    have heq' := tree_one_simple_epath y1 (g_valid := hy1) (g_tree := ht) u v pold qold hpold hqold
    have haold := (hpmem a).mpr ⟨hap, hne⟩
    rw [heq'] at haold
    exact addEdge2_edge_not_in_old_path i a ha q z z hq ((hqmem a).mp haold).1
  · exact tree_no_curcuit y1 ht ⟨z, q, hqne,
      addEdge2_valid_epath_new_to_old y1 h u v e hadd q z z hqh.1 heq, hqnd⟩

omit noemptyedge elistbijective addEdgeExist in
theorem addEdge2_delete_circuit_tree (y1 h i : G) (u v : V) (e : E) (x y : V) (a : E) (p : List E)
    (hy1 : gvalid y1) (hh : gvalid h) (ht : TR y1)
    (huve : vvalid y1 u ∧ vvalid y1 v ∧ ¬evalid y1 e) (hadd : addEdge y1 h u v e)
    (ha : ¬evalid i a) (hi : addEdge i h x y a) (hp : SEP h u p u)
    (hep : e ∈ p) (hap : a ∈ p) (hne : a ≠ e) : TR i :=
  tree_decide i
    (addEdge2_replace_edge_connected y1 h i u v e x y a p hy1 hh ht huve.1 huve.2.1 hadd ha hi hp hap)
    (addEdge2_delete_circuit_no_circuit y1 h i u v e x y a p hy1 hh ht huve.2.2 hadd ha hi hp hep hap hne)

omit stepvalid noemptyedge elistbijective addEdgeExist tr in
theorem circuit_have_pair_cross_edge (i h : G) (u v : V) (e : E) (p : List E) (hh : gvalid h)
    (hu : vvalid i u) (hv : ¬vvalid i v) (hs : step_aux h e u v) (hin : e ∈ p) (hp : SEP h u p u) :
    ∃ x y a, vvalid i x ∧ ¬vvalid i y ∧ step_aux h a x y ∧ a ∈ p ∧ a ≠ e := by
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hin
  obtain ⟨z, hpre, hrest⟩ := valid_epath_app_inv h u p1 (e :: p2) u hp.1
  obtain ⟨t, hstep, hpost⟩ := valid_epath_cons_inv h z e p2 u hrest
  have hn := ListLib.Nodup_split_constructors p1 p2 e hp.2
  rcases GraphLib.step_aux_unique_undirected h e z t u v hh hstep hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨x, y, a, hx, hy, ha, hamem⟩ := valid_epath_cross (vvalid i) h _ _ p2.reverse hu hv
      (valid_epath_rev h _ p2 _ hpost)
    have hamem' := List.mem_reverse.mp hamem
    refine ⟨x, y, a, hx, hy, ha, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hamem')), ?_⟩
    intro heq
    exact hn.2 (heq ▸ hamem')
  · obtain ⟨x, y, a, hx, hy, ha, hamem⟩ := valid_epath_cross (vvalid i) h _ _ p1 hu hv hpre
    refine ⟨x, y, a, hx, hy, ha, List.mem_append.mpr (Or.inl hamem), ?_⟩
    intro heq
    exact hn.1 (heq ▸ hamem)

variable (r : G) {r_valid : gvalid r} [ew : EdgeWeight G E]
include r_valid

theorem prim_step (g1 g2 : G) (u v : V) (e : E)
    (h : gvalid g1 ∧ TR g1 ∧ ∃ y1, MST r y1 ∧ subgraph2 g1 y1)
    (hrstep : step_aux r e u v) (hu : vvalid g1 u) (hv : ¬vvalid g1 v)
    (hadd : addEdge g1 g2 u v e)
    (hmin : min_object_of_subset Z_op_le
      (fun a => ∃ x y, vvalid g1 x ∧ ¬vvalid g1 y ∧ step_aux r a x y) (weight r) e) :
    ∃ y2, MST r y2 ∧ subgraph2 g2 y2 := by
  classical
  obtain ⟨hg1, _, y1, hmst, hsub⟩ := h
  have hlegal := hmst.1
  have hsubr := hlegal.2.2
  have huy1 := hsub.subgraph2_vertex u hu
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
    obtain ⟨x, y, a, hx, hy, ha, hap, hne⟩ := circuit_have_pair_cross_edge g1 h u v e p hh hu hv
      (addEdge2_new_step_uv y1 h u v e hadd2) hep hp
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
    have hay1 := addEdge2_keep_step y1 h u v e hadd2 x y a ha hne
    have hweight : Z_op_le (total_weight r i) (total_weight r y1) := by
      have haddperm := addEdge_elist_permutation y1 h u v e he hadd2
        (bijective_listE y1) (bijective_listE h) (bijective_listE_NoDup y1 hlegal.1)
        (bijective_edges y1 hlegal.1) (bijective_listE_NoDup h hh) (bijective_edges h hh)
      have hremoveperm := addEdge_elist_permutation i h x y a hain hremove
        (bijective_listE i) (bijective_listE h) (bijective_listE_NoDup i hi)
        (bijective_edges i hi) (bijective_listE_NoDup h hh) (bijective_edges h hh)
      exact option_exchange_le (weight r) (bijective_listE y1) (bijective_listE i)
        (bijective_listE h) e a haddperm hremoveperm
        ((bijective_edges y1 hlegal.1 a).mpr (step_evalid y1 a x y hay1))
        (hmin.2 a ⟨x, y, hx, hy, hsubr.subgraph_step_aux x y a hay1⟩)
    refine ⟨i, ⟨⟨hi, ?_, ⟨fun z => (hvertex z).trans (hsubr.subgraph_vertex z), hstepR⟩⟩,
      fun b hb => Z_op_le_trans _ _ _ hweight (hmst.2 b hb)⟩, ⟨?_, ?_⟩⟩
    · exact addEdge2_delete_circuit_tree y1 h i u v e x y a p hlegal.1 hh hlegal.2.1
        ⟨huy1, hvy1, he⟩ hadd2 hain hremove hp hep hap hne
    · exact fun z hz => (hvertex z).mpr (intoOld z hz)
    · intro z w b hb
      rcases (hadd.addEdge_step_aux z w b).mp hb with hb | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have hbh := addEdge2_old_step y1 h u v e hadd2 z w b (hsub.subgraph2_step_aux z w b hb)
        apply addEdge2_keep_step i h x y a hremove z w b hbh
        intro heq
        subst b
        rcases GraphLib.step_aux_unique_undirected h a z w x y hh hbh ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hy (step_vvalid2 g1 _ _ _ hb)
        · exact hy (step_vvalid1 g1 _ _ _ hb)
      · exact addEdge2_keep_step i h x y a hremove _ _ _
          (addEdge2_new_step_uv y1 h _ _ _ hadd2) (Ne.symm hne)
      · exact addEdge2_keep_step i h x y a hremove _ _ _
          (addEdge2_new_step_vu y1 h _ _ _ hadd2) (Ne.symm hne)

end prim
end GraphLib.examples.prim
