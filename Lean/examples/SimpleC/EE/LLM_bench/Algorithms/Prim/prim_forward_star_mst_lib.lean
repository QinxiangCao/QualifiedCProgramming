import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_proof_lib

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open AUXLib SumLib GraphLib GraphLib.undirected.tree MaxMinLib MonadLib.StateRelMonad
open GraphLib.examples.prim GraphLib.LeanSupport
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
def remove_edge_graph (g : G) (e : E) : G :=
  ⟨g.graph_from,g.graph_to,g.graph_weight,g.graph_vertices,g.graph_edges.filter (fun a => a≠e)⟩
local instance : addEdgeGValid G V E := ⟨addEdge_gvalid_concrete⟩
theorem remove_edge_graph_gvalid (g:G) (e:E) (hg:gvalid g):gvalid (remove_edge_graph g e):=by
  intro a ha
  have hm:a∈g.graph_edges ∧ a≠e:=by simpa only[remove_edge_graph,List.mem_filter,decide_eq_true_eq] using ha
  obtain ⟨u,v,hs⟩:=hg a hm.1
  exact ⟨u,v,ha,hs.2⟩

theorem remove_edge_graph_addEdge (g:G) (u v:V) (e:E) (hg:gvalid g) (hs:step_aux g e u v):
    addEdge (remove_edge_graph g e) g u v e:=by
  constructor
  · intro x
    change x∈g.graph_vertices ↔ x∈g.graph_vertices ∨ x=u ∨ x=v
    constructor
    · exact Or.inl
    · rintro (h|rfl|rfl)
      · exact h
      · exact step_vvalid1 g _ _ _ hs
      · exact step_vvalid2 g _ _ _ hs
  · intro a
    change a∈g.graph_edges ↔ a∈g.graph_edges.filter (fun b=>b≠e) ∨ a=e
    simp only[List.mem_filter,decide_eq_true_eq]
    by_cases he:a=e
    · subst a
      exact ⟨fun _=>Or.inr rfl,fun _=>hs.1⟩
    · exact ⟨fun h=>Or.inl ⟨h,he⟩,fun h=>h.elim And.left (fun h=>False.elim (he h))⟩
  · intro x y a
    constructor
    · intro h
      by_cases he:a=e
      · subst a
        refine Or.inr ⟨rfl,?_⟩
        rcases GraphLib.step_aux_unique_undirected g _ x y u v hg h hs with hh|⟨hx,hy⟩
        · exact Or.inl hh
        · exact Or.inr ⟨hx,hy.symm⟩
      · refine Or.inl ⟨?_,h.2⟩
        change a∈g.graph_edges.filter (fun b=>b≠e)
        exact List.mem_filter.mpr ⟨h.1,by simpa only[decide_eq_true_eq] using he⟩
    · rintro (h|⟨he,⟨hx,hy⟩|⟨hx,hy⟩⟩)
      · exact ⟨(List.mem_filter.mp h.1).1,h.2⟩
      · subst a;subst x;subst y;exact hs
      · subst a;subst x;subst y;exact step_sym g _ _ _ hs

theorem remove_edge_exists (g:G) (u v:V) (e:E) (hg:gvalid g) (hs:step_aux g e u v):
    ∃h:G,gvalid h ∧ addEdge h g u v e ∧ vvalid h u ∧ vvalid h v ∧ ¬evalid h e:=by
  refine ⟨remove_edge_graph g e,remove_edge_graph_gvalid g e hg,remove_edge_graph_addEdge g u v e hg hs,
    step_vvalid1 g e u v hs,step_vvalid2 g e u v hs,?_⟩
  intro he
  change e∈g.graph_edges.filter (fun a=>a≠e) at he
  have h:e∈g.graph_edges ∧ e≠e:=by simpa only[remove_edge_graph,List.mem_filter,decide_eq_true_eq] using he
  exact h.2 rfl

theorem Hoare_range_iter_concrete {S A:Type} (body:Int→A→program S A) (I:Int→A→S→Prop)
    (lo hi:Int) (a:A) (hle:lo≤hi)
    (hbody:∀i,lo≤i ∧ i<hi → ∀a,Hoare (I i a) (body i a) (I (i+1))):
    Hoare (I lo a) (range_iter lo hi body a) (I hi):=by
  have h:=Hoare_Rec (fun (p:Int×A) s=>lo≤p.1 ∧ p.1≤hi ∧ I p.1 p.2 s)
    (fun _=>I hi) (range_iter_f hi body) (lo,a)
  have hc:Hoare (fun s=>lo≤lo ∧ lo≤hi ∧ I lo a s) (range_iter lo hi body a) (I hi):=by
    apply h
    intro W hw p s r t hp hr
    rcases p with ⟨j,a0⟩
    rcases hr with ⟨_,s0,⟨hjt,he⟩,a1,s1,hb,ht⟩|⟨_,s0,⟨hjf,he⟩,heq,hstate⟩
    · subst s0
      apply hw (j+1,a1) s1 r t _ ht
      exact ⟨by omega,by omega,hbody j ⟨hp.1,hjt⟩ a0 s a1 s1 hp.2.2 hb⟩
    · have hj:j=hi:=by omega
      subst s0;subst t;subst r;subst j
      exact hp.2.2
  exact fun s r t hp hr=>hc s r t ⟨le_refl _,hle,hp⟩ hr

theorem spanningtree_exist_concrete (g:G) (g_valid:gvalid g) (g_connected:connected g):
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
    obtain ⟨i, hi, hadd, hu, hv, he⟩ := remove_edge_exists h u v e hh hs
    have back : valid_epath (P:=P) i v ps u := addEdge_valid_epath_new_to_old i h u v e hadd v ps u hps hnot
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

theorem connected_have_mst_concrete (g:G) (g_valid:gvalid g) (g_connected:connected g):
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
  obtain ⟨h0, hh0⟩ := spanningtree_exist_concrete g g_valid g_connected
  obtain ⟨l0, hl0, hp0⟩ := complete (bijective_listE h0) (bijective_listE_NoDup h0 hh0.1) (legalEdges h0 hh0)
  obtain ⟨lm, ⟨_, hm, hhm, hpm⟩, hmin⟩ := Z_op_finite_min sum represented sets l0 hl0
    ⟨hl0, h0, hh0, hp0⟩ (fun _ h => h.1)
  refine ⟨hm, hhm, ?_⟩
  intro h hh
  obtain ⟨lh, hlh, hph⟩ := complete (bijective_listE h) (bijective_listE_NoDup h hh.1) (legalEdges h hh)
  have hle := hmin lh ⟨hlh, h, hh, hph⟩
  rw [sumPerm lm _ hpm, sumPerm lh _ hph] at hle
  simpa only [total_weight, List.foldr_map, sum, Function.comp_def] using hle
theorem prim_step_concrete (r:G) (r_valid:gvalid r) (g1 g2 : G) (u v : V) (e : E)
    (h : gvalid g1 ∧ tree (P:=P) g1 ∧ ∃ y1, is_mst (P:=P) r y1 ∧ subgraph2 g1 y1)
    (hrstep : step_aux r e u v) (hu : vvalid g1 u) (hv : ¬vvalid g1 v)
    (hadd : addEdge g1 g2 u v e)
    (hmin : min_object_of_subset Z_op_le
      (fun a => ∃ x y, vvalid g1 x ∧ ¬vvalid g1 y ∧ step_aux r a x y) (weight r) e) :
    ∃ y2, is_mst (P:=P) r y2 ∧ subgraph2 g2 y2 := by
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
  · let h:=add_edge_graph y1 u v e
    have hadd2:=add_edge_graph_addEdge y1 u v e hlegal.1 he
    have hh:gvalid h:=addEdge_gvalid_concrete y1 h u v e hlegal.1 hadd2
    obtain ⟨p, hp, hep, _⟩ := tree_addEdge_have_circuit y1 h u v e
      hlegal.1 hlegal.2.1 huy1 hvy1 he hadd2
    obtain ⟨x, y, a, hx, hy, ha, hap, hne⟩ := circuit_have_pair_cross_edge g1 h u v e p hh hu hv
      (addEdge2_new_step_uv y1 h u v e hadd2) hep hp
    obtain ⟨i, hi, hremove, hix, hiy, hain⟩ := remove_edge_exists h x y a hh ha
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

theorem epath_edges (g:G) (x y:V) (es:List E) (hp:valid_epath (P:=P) g x es y):
    ∀e,e∈es → evalid g e:=by
  induction es generalizing x with
  | nil=>intro e he;exact False.elim (List.not_mem_nil he)
  | cons a es ih=>
    obtain ⟨z,hs,ht⟩:=valid_epath_cons_inv g x a es y hp
    intro e he
    rcases List.mem_cons.mp he with rfl|he
    · exact step_evalid g _ x z hs
    · exact ih z ht e he

theorem epath_subgraph (g h:G) (hs:subgraph g h) (x y:V) (es:List E)
    (hp:valid_epath (P:=P) g x es y):valid_epath (P:=P) h x es y:=by
  induction es generalizing x with
  | nil=>have he:=valid_epath_nil_inv g x y hp;subst x;exact valid_epath_empty h y
  | cons a es ih=>
    obtain ⟨z,ha,ht⟩:=valid_epath_cons_inv g x a es y hp
    exact valid_epath_cons h x a es z y (hs x z a ha) (ih z ht)

theorem connected_subtree_edge_eq (g h:G) (hg:gvalid g) (hh:gvalid h)
    (hc:connected g) (ht:tree (P:=P) h) (hs:subgraph_vertex_eq g h):
    ∀e,evalid g e ↔ evalid h e:=by
  intro e
  constructor
  · exact sub_evalid g h (g_valid1:=hg) hs.subgraph_step_aux e
  · intro he
    classical
    by_contra hno
    obtain ⟨u,v,hstep⟩:=hh e he
    have hu: vvalid g u:=(hs.subgraph_vertex u).mpr (step_vvalid1 h e u v hstep)
    have hv: vvalid g v:=(hs.subgraph_vertex v).mpr (step_vvalid2 h e u v hstep)
    obtain ⟨p,hp⟩:=reachable_valid_epath (P:=P) g u v (hc u v hu hv)
    obtain ⟨q,hq⟩:=valid_epath_simple_directed g (g_valid:=hg) u p v hp
    have hnot:e∉q:=fun he'=>hno (epath_edges g u v q hq.1 e he')
    apply tree_no_curcuit h ht
    refine ⟨u,q++[e],by intro he;have hl:=congrArg List.length he;simp only[List.length_append,List.length_cons,List.length_nil] at hl;omega,?_,?_⟩
    · exact valid_epath_snoc h u q v u e (epath_subgraph g h hs.subgraph_step_aux u v q hq.1) (step_sym h e u v hstep)
    · exact (List.nodup_cons.mpr ⟨hnot,hq.2⟩).perm (List.perm_append_comm (l₁:=[e]) (l₂:=q))

theorem mst_from_full_subtree (g h y:G) (hg:gvalid g) (hh:gvalid h) (ht:tree (P:=P) h)
    (hm:is_mst (P:=P) g y) (hs:subgraph2 h y)
    (hlen:Zlength (bijective_listV h)=Zlength (bijective_listV g)):is_mst (P:=P) g h:=by
  have hvsub:(bijective_listV h)⊆bijective_listV g:=by
    intro v hv
    exact (bijective_vertices g hg v).mpr ((hm.1.2.2.subgraph_vertex v).mp
      (hs.subgraph2_vertex v ((bijective_vertices h hh v).mp hv)))
  have hp:(bijective_listV h).Perm (bijective_listV g):=
    (List.subperm_of_subset (bijective_listV_NoDup h hh) hvsub).perm_of_length_le
      (Nat.le_of_eq (Int.ofNat.inj hlen).symm)
  have hvg:∀v,vvalid h v ↔ vvalid g v:=by
    intro v
    exact (bijective_vertices h hh v).symm.trans ((hp.mem_iff).trans (bijective_vertices g hg v))
  have hstep:subgraph h g:=fun x z e he=>hm.1.2.2.subgraph_step_aux x z e (hs.subgraph2_step_aux x z e he)
  have he:=connected_subtree_edge_eq h y hh hm.1.1 (tree_connected h ht) hm.1.2.1
    ⟨fun v=>(hvg v).trans (hm.1.2.2.subgraph_vertex v).symm,hs.subgraph2_step_aux⟩
  have hep:(bijective_listE h).Perm (bijective_listE y):=by
    apply (List.perm_ext_iff_of_nodup (bijective_listE_NoDup h hh) (bijective_listE_NoDup y hm.1.1)).mpr
    intro e
    exact (bijective_edges h hh e).trans ((he e).trans (bijective_edges y hm.1.1 e).symm)
  have hweight:total_weight g h=total_weight g y:=by
    unfold total_weight
    apply (hep.map (weight g)).foldr_eq'
    intro a _ b _ z
    rw[Z_op_plus_assoc,Z_op_plus_comm b,←Z_op_plus_assoc]
  refine ⟨⟨hh,ht,⟨hvg,hstep⟩⟩,?_⟩
  intro q hq
  rw[hweight]
  exact hm.2 q hq

def prim_invariant (g:G) (i:Int) (s:St):Prop:=
  gvalid s.graph_in_state ∧ tree (P:=P) s.graph_in_state ∧
  (∃y:G,is_mst (P:=P) g y ∧ subgraph2 s.graph_in_state y) ∧ state_vertex_count s=i+1

theorem initSt_tree (g:G) (src:V):tree (P:=P) (initSt g src).graph_in_state:=by
  apply tree_decide
  · intro x y hx hy
    have hx':=(initSt_vvalid g src x).mp hx
    have hy':=(initSt_vvalid g src y).mp hy
    subst x;subst y;exact ⟨0,rfl⟩
  · rintro ⟨u,es,hne,hp⟩
    cases es with
    | nil=>exact hne rfl
    | cons e es=>
      obtain ⟨v,hs,_⟩:=valid_epath_cons_inv _ u e es u hp.1
      exact List.not_mem_nil hs.1

theorem prim_invariant_init (g:G) (src:V) (h:PrimEnv g src):prim_invariant g 0 (initSt g src):=by
  refine ⟨empty_graph_valid_of g src,initSt_tree g src,?_,?_⟩
  · obtain ⟨y,hy⟩:=connected_have_mst_concrete g h.prim_graph_valid h.prim_connected
    refine ⟨y,hy,?_,?_⟩
    · intro v hv
      have he:=(initSt_vvalid g src v).mp hv
      subst v
      exact (hy.1.2.2.subgraph_vertex src).mpr h.prim_src_valid
    · intro x z e he
      exact False.elim (List.not_mem_nil he.1)
  · exact initSt_state_vertex_count g src

theorem prim_invariant_step (g:G) (hg:gvalid g) (i:Int):
    Hoare (prim_invariant g i) (Prim_body g) (fun _=>prim_invariant g (i+1)):=by
  intro s r t hi hr
  rcases hr with ⟨e,s0,⟨hmin,he0⟩,⟨u,v⟩,s1,⟨⟨hu,hout,hstep⟩,he1⟩,ha⟩
  subst s0;subst s1
  have hnew:=prim_step_concrete g hg s.graph_in_state t.graph_in_state u v e
    ⟨hi.1,hi.2.1,hi.2.2.1⟩ hstep hu hout ha hmin
  have hne:¬evalid s.graph_in_state e:=by
    intro he
    obtain ⟨x,y,hs⟩:=hi.1 e he
    apply hout
    obtain ⟨ymst,hmst,hsub⟩ := hi.2.2.1
    have hxyg := hmst.1.2.2.subgraph_step_aux _ _ _ (hsub.subgraph2_step_aux _ _ _ hs)
    rcases step_aux_unique_undirected g e u v x y hg hstep hxyg with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact hy ▸ step_vvalid2 s.graph_in_state e x y hs
    · exact hy ▸ step_vvalid1 s.graph_in_state e x y hs
  have hvalid:=addEdge_gvalid_concrete _ _ u v e hi.1 ha
  refine ⟨hvalid,addEdge_tree _ _ (g_valid1:=hi.1) (Hu:=hu) (Hv:=hout) (He:=hne) ha hi.2.1,hnew,?_⟩
  have hp:=addEdge_vlist_permutation _ _ u v e hu hout ha _ _
    (bijective_listV_NoDup _ hi.1) (bijective_vertices _ hi.1)
    (bijective_listV_NoDup _ hvalid) (bijective_vertices _ hvalid)
  have he:state_vertex_count t=state_vertex_count s+1:=by
    unfold state_vertex_count Zlength
    rw[hp.length_eq,List.length_cons]
    simp only[Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one]
  rw[he,hi.2.2.2]

theorem Prim2_correct_concrete (g:G) (src:V) (h:PrimEnv g src):
    Hoare (initStPred g src) (Prim2 g) (fun _ s=>return_is_mst g s.graph_in_state):=by
  have hn:1≤Zlength (bijective_listV g):=by
    have hs:src∈bijective_listV g:=(bijective_vertices g h.prim_graph_valid src).mpr h.prim_src_valid
    have he:(bijective_listV g)≠[]:=by intro he;rw[he] at hs;exact List.not_mem_nil hs
    have hp:=List.length_pos_iff.mpr he
    unfold Zlength
    simp only[Int.ofNat_eq_coe]
    omega
  have hr:=Hoare_range_iter_concrete (fun _ _=>Prim_body g) (fun i (_:Unit)=>prim_invariant g i)
    0 (Zlength (bijective_listV g)-1) () (by omega)
    (fun i _ _=>prim_invariant_step g h.prim_graph_valid i)
  intro s r t hs ht
  change s=initSt g src at hs
  subst s
  have hi:=hr _ r t (prim_invariant_init g src h) ht
  obtain ⟨y,hy,hsub⟩:=hi.2.2.1
  apply mst_from_full_subtree g t.graph_in_state y h.prim_graph_valid hi.1 hi.2.1 hy hsub
  simpa only[Int.sub_add_cancel] using hi.2.2.2


end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
