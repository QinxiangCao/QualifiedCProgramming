import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open AUXLib FP SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

def neighbor_visited (g:AdjGraph) (s:KSt) (v:Int) : Prop :=
  ∀w,GraphLib.step g v w → s.visited2 w
def DFSSccStable (root:Int) (base s:KSt) : Prop :=
  s.scc_id root=base.scc_id root ∧ s.visited1=base.visited1 ∧
  s.finish=base.finish ∧ s.scc_next=base.scc_next
def scc_post (g:AdjGraph) (root u:Int) (base s:KSt) : Prop :=
  s.visited2 u ∧ (∀v,base.visited2 v → s.visited2 v) ∧
  (∀v,s.visited2 v → base.visited2 v ∨ neighbor_visited g s v) ∧
  s.scc_id u=s.scc_id root ∧
  (∀v,base.visited2 v → v≠u → s.scc_id v=base.scc_id v) ∧ DFSSccStable root base s
def scc_loop_inv (g:AdjGraph) (root u:Int) (base:KSt) (edges:(Int×Int) → Prop) (s:KSt) : Prop :=
  s.visited2 u ∧ (∀v,base.visited2 v → s.visited2 v) ∧
  (∀v,s.visited2 v → base.visited2 v ∨ v=u ∨ neighbor_visited g s v) ∧
  (∀e v,edges e → step_aux g e u v → s.visited2 v) ∧
  s.scc_id u=s.scc_id root ∧
  (∀v,base.visited2 v → v≠u → s.scc_id v=base.scc_id v) ∧ DFSSccStable root base s
def scc_body (g:AdjGraph) (root u:Int) (W:Int → program KSt Unit) (edges:(Int×Int) → Prop)
    : program KSt (CntOrBrk ((Int×Int) → Prop) Unit) :=
  choice
    (e <- any (Int×Int) ;; v <- any Int ;;
     test (fun _ => ¬edges e) ;; test (fun s => ¬s.visited2 v) ;;
     test (fun _ => step_aux g e u v) ;; W v ;;
     MonadErr.ret (.by_continue (fun a => edges a ∨ a=e)))
    (test (fun s => ∀e v,step_aux g e u v → edges e ∨ s.visited2 v) ;;
     assertS (fun s => s.scc_id u=s.scc_id root) ;; MonadErr.ret (.by_break ()))

theorem dfs_scc_unfold (g:AdjGraph) (root u:Int) :
    FP.equiv (dfs_scc g root u) (DFS_scc_f g root (dfs_scc g root) u) := by
  have hm : mono_cont (DFS_scc_f g root) := by
    apply mono_cont_intro
    intro v
    change mono_cont (fun W => visit2 v ;; set_scc_id v root ;;
      repeat_break (scc_body g root v W) (fun _ => False))
    apply mono_cont_bind
    · exact mono_cont_const _
    · intro _
      apply mono_cont_bind
      · exact mono_cont_const _
      · intro _
        apply mono_cont_at
        unfold repeat_break
        apply mono_cont_Rec
        · intro W
          unfold repeat_break_f
          err_mono_cont_auto
        · intro R
          unfold repeat_break_f scc_body
          apply mono_cont_pointwise
          intro edges
          err_mono_cont_auto
  exact Rec_unfold (DFS_scc_f g root) hm u

theorem scc_loop_inv_recurse {g:AdjGraph} {root u v:Int} {base a b:KSt} {edges:(Int×Int) → Prop} {e:Int×Int}
    (ha:scc_loop_inv g root u base edges a) (hv:¬a.visited2 v) (hstep:step_aux g e u v)
    (hb:scc_post g root v a b) : scc_loop_inv g root u base (fun x => edges x ∨ x=e) b := by
  rcases ha with ⟨hu,hm,hneigh,hedges,hsid,hold,hstable⟩
  rcases hb with ⟨hchild,hm',hneigh',hsid',hold',hst'⟩
  refine ⟨hm' u hu,fun x hx => hm' x (hm x hx),?_,?_,?_,?_,?_⟩
  · intro x hx
    rcases hneigh' x hx with hx|hx
    · rcases hneigh x hx with hx|hx|hx
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (fun w hw => hm' w (hx w hw)))
    · exact Or.inr (Or.inr hx)
  · intro e' w he hw
    rcases he with he|rfl
    · exact hm' w (hedges e' w he hw)
    · have hvw : v=w := (Prod.mk.inj (hstep.1.symm.trans hw.1)).2
      subst w
      exact hchild
  · rw [hold' u hu (by intro h; subst v; exact hv hu),hst'.1]
    exact hsid
  · intro x hx hxu
    rw [hold' x (hm x hx) (by intro h; subst v; exact hv (hm x hx))]
    exact hold x hx hxu
  · exact ⟨hst'.1.trans hstable.1,hst'.2.1.trans hstable.2.1,
      hst'.2.2.1.trans hstable.2.2.1,hst'.2.2.2.trans hstable.2.2.2⟩

theorem scc_loop_inv_exit {g:AdjGraph} {root u:Int} {base s:KSt} {edges:(Int×Int) → Prop}
    (h:scc_loop_inv g root u base edges s)
    (hclose:∀e v,step_aux g e u v → edges e ∨ s.visited2 v) : scc_post g root u base s := by
  rcases h with ⟨hu,hm,hneigh,hedges,hsid,hold,hstable⟩
  refine ⟨hu,hm,?_,hsid,hold,hstable⟩
  intro x hx
  rcases hneigh x hx with hx|rfl|hx
  · exact Or.inl hx
  · right
    rintro w ⟨e,he⟩
    exact (hclose e w he).elim (fun hd => hedges e w hd he) id
  · exact Or.inr hx

theorem dfs_scc_neighbor_visited (g:AdjGraph) (root u:Int) (base:KSt) :
    Hoare (fun s => s=base) (dfs_scc g root u) (fun _ s => scc_post g root u base s) := by
  unfold dfs_scc
  apply Hoare_Rec_logicv (DFS_scc_f g root) (fun _ base s => s=base)
    (fun u base _ s => scc_post g root u base s) u base
  intro W ih u base
  change Hoare (fun s => s=base)
    (visit2 u ;; set_scc_id u root ;; repeat_break (scc_body g root u W) (fun _ => False)) _
  apply Hoare_bind _ (fun _ s =>
    (∀v,s.visited2 v ↔ base.visited2 v ∨ v=u) ∧ s.scc_id=base.scc_id ∧
      s.visited1=base.visited1 ∧ s.finish=base.finish ∧ s.scc_next=base.scc_next)
  · constructor
    · rintro _ s t rfl h
      exact ⟨h.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.1,h.2.2.2.2.2⟩
    · intro s hs h; exact h
  · intro _
    apply Hoare_state_intro
    rintro a ⟨hv,hsid,hvis,hfin,hnext⟩
    apply Hoare_bind _ (fun _ s => scc_loop_inv g root u base (fun _ => False) s)
    · constructor
      · intro result a' b he hb
        subst a'
        change b.scc_id u=a.scc_id root ∧ _ at hb
        rcases hb with ⟨hu,hother,ht,hf,hv1,hv2,hn⟩
        have hr : b.scc_id root=base.scc_id root := by
          by_cases h:root=u
          · subst root; rw [hu,hsid]
          · rw [hother root h,hsid]
        refine ⟨?_,?_,?_,?_,?_,?_,hr,hv1.trans hvis,hf.trans hfin,hn.trans hnext⟩
        · rw [hv2]; exact (hv u).mpr (Or.inr rfl)
        · intro v hv0; rw [hv2]; exact (hv v).mpr (Or.inl hv0)
        · intro v hvb
          rw [hv2] at hvb
          exact (hv v).mp hvb |>.elim Or.inl (fun h => Or.inr (Or.inl h))
        · intro e v h; exact False.elim h
        · rw [hu,hsid,hr]
        · intro v hv0 hvu; rw [hother v hvu,hsid]
      · intro s hs h; exact h
    · intro _
      apply Hoare_repeat_break (scc_body g root u W) (scc_loop_inv g root u base)
      intro edges
      unfold scc_body
      apply Hoare_choice
      · apply Hoare_any_bind; intro e
        apply Hoare_any_bind; intro v
        apply Hoare_assumeS_bind
        apply Hoare_assumeS_bind
        apply Hoare_assumeS_bind
        apply Hoare_state_intro
        rintro a ⟨⟨⟨ha,he⟩,hv⟩,hstep⟩
        apply Hoare_bind _ (fun _ b => scc_post g root v a b)
        · exact ih v a
        · intro _
          apply Hoare_ret
          intro b hb
          exact scc_loop_inv_recurse ha hv hstep hb
      · apply Hoare_assumeS_bind
        apply (Hoare_assertS_bind _ _ _ _ (fun s h => h.1.2.2.2.2.1)).mpr
        apply Hoare_ret
        intro s hs
        exact scc_loop_inv_exit hs.1 hs.2

end
end Kosaraju
