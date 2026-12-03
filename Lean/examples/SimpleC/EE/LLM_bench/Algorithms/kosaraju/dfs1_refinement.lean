import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_refinement
import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs1_sequence_lib
namespace Kosaraju
open AUXLib FP SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

theorem safe_bind_iff {S A B:Type} (s:S) (c:program S A) (f:A → program S B) (X:B → S → Prop) :
    safe s (MonadErr.bind c f) X ↔ safe s c (fun r t => safe t (f r) X) := wp_bind c f X s
theorem safe_ret_iff {S A:Type} (s:S) (a:A) (X:A → S → Prop) : safe s (MonadErr.ret a) X ↔ X a s := wp_ret a X s

def finish_body (g:AdjGraph) (u:Int) (W:Int → program KSt Unit) (edges:(Int×Int) → Prop)
    : program KSt (CntOrBrk ((Int×Int) → Prop) Unit) :=
  choice
    (e <- any (Int×Int) ;; v <- any Int ;;
     test (fun _ => ¬edges e) ;; test (fun s => ¬s.visited1 v) ;;
     test (fun _ => step_aux g e v u) ;;
     pre <- get (fun s pre => pre=s) ;; W v ;;
     assertS (fun s => DFSFinishInv g s ∧ s.visited1 v ∧ ∀x,pre.visited1 x → s.visited1 x) ;;
     MonadErr.ret (.by_continue (fun a => edges a ∨ a=e)))
    (test (fun s => ∀e v,step_aux g e v u → edges e ∨ s.visited1 v) ;;
     assertS (DFSFinishInv g) ;;
     assertS (fun s => s.timer=cardV g (fun v => s.finish v≠0)) ;;
     t <- get (fun s t => t=s.timer) ;; set_finish u t ;; MonadErr.ret (.by_break ()))
def finish_rest (g:AdjGraph) (u:Int) (edges:(Int×Int) → Prop) : program KSt Unit :=
  repeat_break (finish_body g u (dfs_finish g)) edges

theorem dfs_finish_unfold (g:AdjGraph) (u:Int) :
    FP.equiv (dfs_finish g u) (DFS_finish_f g (dfs_finish g) u) := by
  have hm : mono_cont (DFS_finish_f g) := by
    apply mono_cont_intro
    intro v
    change mono_cont (fun W => visit1 v ;; repeat_break (finish_body g v W) (fun _ => False))
    apply mono_cont_bind
    · exact mono_cont_const _
    · intro _
      apply mono_cont_at
      unfold repeat_break
      apply mono_cont_Rec
      · intro W; unfold repeat_break_f; err_mono_cont_auto
      · intro R; unfold repeat_break_f finish_body
        apply mono_cont_pointwise
        intro edges
        err_mono_cont_auto
  exact Rec_unfold (DFS_finish_f g) hm u

theorem finish_rest_choose {g:AdjGraph} {u v:Int} {edges:(Int×Int) → Prop} {s:KSt}
    {X:Unit → KSt → Prop} (h:safe s (finish_rest g u edges) X)
    (hn:¬edges (v,u)) (hv:¬s.visited1 v) (he:step_aux g (v,u) v u) :
    safe s (pre <- get (fun s pre => pre=s) ;; dfs_finish g v ;;
      assertS (fun s => DFSFinishInv g s ∧ s.visited1 v ∧ ∀x,pre.visited1 x → s.visited1 x) ;;
      finish_rest g u (fun e => edges e ∨ e=(v,u))) X := by
  have hu := repeat_break_unfold_apply (finish_body g u (dfs_finish g)) edges
  have h0 := (wp_progequiv _ _ X hu s).mpr h
  have h1 := (wp_bind _ _ _ s).mp h0
  have h2 := (wp_choice _ _ _ s).mp h1 |>.1
  have h3 := safe_bind_pick h2 (r:=(v,u)) (t:=s) rfl
  have h4 := safe_bind_pick h3 (r:=v) (t:=s) rfl
  have h5 := safe_bind_pick h4 (r:=()) (t:=s) ⟨rfl,hn⟩
  have h6 := safe_bind_pick h5 (r:=()) (t:=s) ⟨rfl,hv⟩
  have h7 := safe_bind_pick h6 (r:=()) (t:=s) ⟨rfl,he⟩
  apply (wp_bind _ _ _ s).mpr
  have h8 := (wp_bind _ _ _ s).mp h7
  refine ⟨h8.1,?_⟩
  intro pre t hget
  apply (wp_bind _ _ _ t).mpr
  have h9 := (wp_bind _ _ _ t).mp (h8.2 pre t hget)
  refine ⟨h9.1,?_⟩
  intro r t' hchild
  apply (wp_bind _ _ _ t').mpr
  have h10 := (wp_bind _ _ _ t').mp (h9.2 r t' hchild)
  refine ⟨h10.1,?_⟩
  intro r' t'' hassert
  exact (h10.2 r' t'' hassert).2 (.by_continue (fun e => edges e ∨ e=(v,u))) t'' ⟨rfl,rfl⟩

theorem finish_rest_finish {g:AdjGraph} {u:Int} {edges:(Int×Int) → Prop} {s:KSt}
    {X:Unit → KSt → Prop} (h:safe s (finish_rest g u edges) X)
    (hc:∀e v,step_aux g e v u → edges e ∨ s.visited1 v) : safe s (finish_tail g u) X := by
  have hu := repeat_break_unfold_apply (finish_body g u (dfs_finish g)) edges
  have h0 := (wp_progequiv _ _ X hu s).mpr h
  have h1 := (wp_bind _ _ _ s).mp h0
  have h2 := (wp_choice _ _ _ s).mp h1 |>.2
  have h3 := safe_bind_pick h2 (r:=()) (t:=s) ⟨rfl,hc⟩
  apply (wp_bind _ _ _ s).mpr
  have h4 := (wp_bind _ _ _ s).mp h3
  refine ⟨h4.1,?_⟩
  intro r t ha
  apply (wp_bind _ _ _ t).mpr
  have h5 := (wp_bind _ _ _ t).mp (h4.2 r t ha)
  refine ⟨h5.1,?_⟩
  intro r' t' hb
  apply (wp_bind _ _ _ t').mpr
  have h6 := (wp_bind _ _ _ t').mp (h5.2 r' t' hb)
  refine ⟨h6.1,?_⟩
  intro clock t'' hg
  have h7 := (wp_bind _ _ _ t'').mp (h6.2 clock t'' hg)
  refine ⟨h7.1,?_⟩
  intro result final hs
  have h8 := (h7.2 result final hs).2 (.by_break ()) final ⟨rfl,rfl⟩
  cases result
  exact (wp_ret _ _ final).mp h8

theorem dfs_finish_cursor_sim {g:AdjGraph} {col row vis fin:List Int} {u:Int}
    (hw:csr_wf1 g col row vis fin) (hf:csr1_faithful g col row) (hu:adj_vvalid g u)
    (fuel:Nat) : ∀(i:Int) (s:KSt) (edges:(Int×Int) → Prop) (X:Unit → KSt → Prop),
    (csr_hi u row-i).toNat=fuel → csr_lo u row≤i →
    (∀e,edges e → ∃j,(csr_lo u row≤j ∧ j<i) ∧ e=(Znth j col 0,u)) →
    (∀j,(csr_lo u row≤j ∧ j<i) → s.visited1 (Znth j col 0)) →
    safe s (finish_rest g u edges) X → safe s (dfs_finish_from g col row u i) X := by
  induction fuel with
  | zero =>
    intro i s edges X hn hi he hp hs
    have hexit:csr_hi u row≤i := by omega
    rw [dfs_finish_from_exit g col row u i hexit]
    apply finish_rest_finish hs
    intro e v hstep
    right
    rcases (hf u v hu hstep.2.1).mp ⟨e,hstep⟩ with ⟨j,hj,hv⟩
    rw [←hv]
    exact hp j ⟨hj.1,by omega⟩
  | succ fuel ih =>
    intro i s edges X hn hi he hp hs
    have hlt:i<csr_hi u row := by omega
    have hn':(csr_hi u row-(i+1)).toNat=fuel := by omega
    have hbounds : 0≤i ∧ i<m_of row :=
      ⟨le_trans (hw.2.2.2.2.2.1 u hu) hi,lt_of_lt_of_le hlt (hw.2.2.2.2.2.2.1 u hu)⟩
    have hv := hw.2.2.2.2.2.2.2.1 i hbounds
    rw [dfs_finish_from_step g col row u i hlt]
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
      have hnedge : ¬edges (Znth i col 0,u) := by
        intro hx
        rcases he _ hx with ⟨j,hj,hpair⟩
        exact hm ((Prod.mk.inj hpair).1.symm ▸ hp j hj)
      rcases (hf u (Znth i col 0) hu hv).mpr ⟨i,⟨hi,hlt⟩,rfl⟩ with ⟨e,hstep⟩
      have hstep' : step_aux g (Znth i col 0,u) (Znth i col 0) u := hstep.1 ▸ hstep
      have hchosen := (wp_bind _ _ _ s).mp (finish_rest_choose hs hnedge hm hstep')
      apply (wp_bind _ _ _ s).mpr
      refine ⟨hchosen.1,?_⟩
      intro pre t0 hget
      have hpre : pre=s := hget.1
      have ht0 : s=t0 := hget.2
      subst pre
      subst t0
      have hchild := (wp_bind _ _ _ s).mp (hchosen.2 s s ⟨rfl,rfl⟩)
      apply (wp_bind _ _ _ s).mpr
      refine ⟨hchild.1,?_⟩
      intro r t ht
      have hassert := (wp_bind _ _ _ t).mp (hchild.2 r t ht)
      apply (wp_bind _ _ _ t).mpr
      refine ⟨hassert.1,?_⟩
      rintro r' t' ⟨rfl,hpost⟩
      apply ih (i+1) t (fun e => edges e ∨ e=(Znth i col 0,u)) X hn' (by omega)
      · intro e hx
        rcases hx with hx|rfl
        · rcases he e hx with ⟨j,hj,heq⟩; exact ⟨j,⟨hj.1,by omega⟩,heq⟩
        · exact ⟨i,⟨hi,by omega⟩,rfl⟩
      · intro j hj
        by_cases hji:j=i
        · subst j; exact hpost.2.1
        · exact hpost.2.2 _ (hp j ⟨hj.1,by omega⟩)
      · exact hassert.2 r' t ⟨rfl,hpost⟩
end
end Kosaraju
