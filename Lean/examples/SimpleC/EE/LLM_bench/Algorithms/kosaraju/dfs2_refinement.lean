import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_correctness
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_array_lib
namespace Kosaraju
open AUXLib FP SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

theorem safe_bind_pick {S A B:Type} {s t:S} {r:A} {c:program S A} {f:A → program S B}
    {X:B → S → Prop} (h:safe s (MonadErr.bind c f) X) (hn:c.nrm s r t) : safe t (f r) X :=
  ((wp_bind c f X s).mp h).2 r t hn

def scc_rest (g:AdjGraph) (root u:Int) (edges:(Int×Int) → Prop) : program KSt Unit :=
  repeat_break (scc_body g root u (dfs_scc g root)) edges

theorem scc_rest_choose {g:AdjGraph} {root u v:Int} {edges:(Int×Int) → Prop} {s:KSt}
    {X:Unit → KSt → Prop} (h:safe s (scc_rest g root u edges) X)
    (hn:¬edges (u,v)) (hv:¬s.visited2 v) (he:step_aux g (u,v) u v) :
    safe s (dfs_scc g root v ;; scc_rest g root u (fun e => edges e ∨ e=(u,v))) X := by
  have hu := (repeat_break_unfold_apply (scc_body g root u (dfs_scc g root)) edges)
  have h0 := ((wp_progequiv _ _ X hu s).mpr h)
  have h1 := (wp_bind _ _ _ s).mp h0
  have h2 := (wp_choice _ _ _ s).mp h1 |>.1
  have h3 := safe_bind_pick h2 (r:= (u,v)) (t:=s) rfl
  have h4 := safe_bind_pick h3 (r:=v) (t:=s) rfl
  have h5 := safe_bind_pick h4 (r:=()) (t:=s) ⟨rfl,hn⟩
  have h6 := safe_bind_pick h5 (r:=()) (t:=s) ⟨rfl,hv⟩
  have h7 := safe_bind_pick h6 (r:=()) (t:=s) ⟨rfl,he⟩
  apply (wp_bind _ _ _ s).mpr
  have h8 := (wp_bind _ _ _ s).mp h7
  refine ⟨h8.1,?_⟩
  intro r t ht
  exact (h8.2 r t ht).2 (.by_continue (fun e => edges e ∨ e=(u,v))) t ⟨rfl,rfl⟩

theorem scc_rest_finish {g:AdjGraph} {root u:Int} {edges:(Int×Int) → Prop} {s:KSt}
    {X:Unit → KSt → Prop} (h:safe s (scc_rest g root u edges) X)
    (hc:∀e v,step_aux g e u v → edges e ∨ s.visited2 v) : X () s := by
  have hu := (repeat_break_unfold_apply (scc_body g root u (dfs_scc g root)) edges)
  have h0 := ((wp_progequiv _ _ X hu s).mpr h)
  have h1 := (wp_bind _ _ _ s).mp h0
  have h2 := (wp_choice _ _ _ s).mp h1 |>.2
  have h3 := safe_bind_pick h2 (r:=()) (t:=s) ⟨rfl,hc⟩
  have h4 := (wp_bind _ _ _ s).mp h3
  have h5 := (wp_assertS _ _ s).mp h4 |>.2
  have h6 := (wp_ret _ _ s).mp h5
  exact (wp_ret _ _ s).mp h6

theorem dfs_scc_cursor_sim {g:AdjGraph} {col row vis sid:List Int} {root u:Int}
    (hw:csr_wf2 g col row vis sid) (hf:csr2_faithful g col row) (hu:adj_vvalid g u)
    (fuel:Nat) : ∀(i:Int) (s:KSt) (edges:(Int×Int) → Prop) (X:Unit → KSt → Prop),
    (csr_hi u row-i).toNat=fuel → csr_lo u row≤i →
    (∀e,edges e → ∃j,(csr_lo u row≤j ∧ j<i) ∧ e=(u,Znth j col 0)) →
    (∀j,(csr_lo u row≤j ∧ j<i) → s.visited2 (Znth j col 0)) →
    safe s (scc_rest g root u edges) X → safe s (dfs_scc_from g col row root u i) X := by
  induction fuel with
  | zero =>
    intro i s edges X hn hi he hp hs
    have hexit:csr_hi u row≤i := by omega
    rw [dfs_scc_from_exit g col row root u i hexit]
    apply (wp_ret _ _ s).mpr
    apply scc_rest_finish hs
    intro e v hstep
    right
    rcases (hf u v hu hstep.2.2.1).mp ⟨e,hstep⟩ with ⟨j,hj,hv⟩
    rw [←hv]
    exact hp j ⟨hj.1,by omega⟩
  | succ fuel ih =>
    intro i s edges X hn hi he hp hs
    have hlt:i<csr_hi u row := by omega
    have hn':(csr_hi u row-(i+1)).toNat=fuel := by omega
    have hbounds : 0≤i ∧ i<m_of row :=
      ⟨le_trans (hw.2.2.2.2.2.1 u hu) hi,lt_of_lt_of_le hlt (hw.2.2.2.2.2.2.1 u hu)⟩
    have hv := hw.2.2.2.2.2.2.2.1 i hbounds
    rw [dfs_scc_from_step g col row root u i hlt]
    apply (wp_choice _ _ _ s).mpr
    constructor
    · apply (wp_bind _ _ _ s).mpr
      refine ⟨False.elim,?_⟩
      rintro r t ⟨rfl,hm⟩
      apply ih (i+1) s edges X hn' (by omega)
      · intro e hh; rcases he e hh with ⟨j,hj,heq⟩; exact ⟨j,⟨hj.1,by omega⟩,heq⟩
      · intro j hj
        by_cases hji:j=i
        · subst j; exact hm
        · exact hp j ⟨hj.1,by omega⟩
      · exact hs
    · apply (wp_bind _ _ _ s).mpr
      refine ⟨False.elim,?_⟩
      rintro r t ⟨rfl,hm⟩
      have hnedge : ¬edges (u,Znth i col 0) := by
        intro hx
        rcases he _ hx with ⟨j,hj,hpair⟩
        have heq := (Prod.mk.inj hpair).2
        exact hm (heq.symm ▸ hp j hj)
      rcases (hf u (Znth i col 0) hu hv).mpr ⟨i,⟨hi,hlt⟩,rfl⟩ with ⟨e,hstep⟩
      have hstep' : step_aux g (u,Znth i col 0) u (Znth i col 0) := hstep.1 ▸ hstep
      have hchosen := (wp_bind _ _ _ s).mp (scc_rest_choose hs hnedge hm hstep')
      apply (wp_bind _ _ _ s).mpr
      refine ⟨hchosen.1,?_⟩
      intro r t ht
      have hpost := (dfs_scc_neighbor_visited g root (Znth i col 0) s).1 r s t rfl ht
      apply ih (i+1) t (fun e => edges e ∨ e=(u,Znth i col 0)) X hn' (by omega)
      · intro e hx
        rcases hx with hx|rfl
        · rcases he e hx with ⟨j,hj,heq⟩; exact ⟨j,⟨hj.1,by omega⟩,heq⟩
        · exact ⟨i,⟨hi,by omega⟩,rfl⟩
      · intro j hj
        by_cases hji:j=i
        · subst j; exact hpost.1
        · exact hpost.2.1 _ (hp j ⟨hj.1,by omega⟩)
      · exact hchosen.2 r t ht

theorem dfs2_entry_close {g:AdjGraph} {col row vis sid:List Int} {root u rootv:Int}
    {X:Unit → KSt → Prop} (hw:csr_wf2 g col row vis sid) (hf:csr2_faithful g col row)
    (hu:adj_vvalid g u) (hr:adj_vvalid g root)
    (hs:safeExec (pre_dfs2 g col row vis sid rootv) (dfs_scc g root u) X) :
    safeExec (pre_dfs2 g col row (replace_Znth u 1 vis) (replace_Znth u (Znth root sid 0) sid) rootv)
      (dfs_scc_from g col row root u (csr_lo u row)) X := by
  have hseq : safeExec (pre_dfs2 g col row vis sid rootv)
      (visit2 u ;; set_scc_id u root ;; scc_rest g root u (fun _ => False)) X := by
    rcases hs with ⟨s,hp,hs⟩
    exact ⟨s,hp,(wp_progequiv _ _ X (dfs_scc_unfold g root u) s).mpr hs⟩
  have hmark := highstepbind_derive _ _ _ () _ (visit2_pre_step hw.2.2.1 hu) X hseq
  have hlabel := highstepbind_derive _ _ _ () _ (set_scc_id_pre_step hw.2.2.2.1 hu hr) X hmark
  rcases hlabel with ⟨s,hp,hs⟩
  refine ⟨s,hp,dfs_scc_cursor_sim hw hf hu _ _ s _ X rfl (le_refl _) ?_ ?_ hs⟩
  · intro e he; exact False.elim he
  · intro j hj; omega
end
end Kosaraju
