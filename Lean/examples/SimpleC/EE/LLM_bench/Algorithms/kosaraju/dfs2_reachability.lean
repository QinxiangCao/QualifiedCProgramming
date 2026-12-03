import SimpleC.EE.LLM_bench.Algorithms.kosaraju.dfs2_correctness
import MonadLib.MonadErr.MonadErrHoarePartial
namespace Kosaraju
open AUXLib FP SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
noncomputable section

def scc_reachable_post (g:AdjGraph) (u:Int) (base s:KSt) : Prop :=
  ∀v,s.visited2 v → base.visited2 v ∨ reachable g u v

theorem dfs_scc_reachable (g:AdjGraph) (root u:Int) (base:KSt) :
    Hoare_nrm (fun s => s=base) (dfs_scc g root u) (fun _ s => scc_reachable_post g u base s) := by
  unfold dfs_scc Rec
  apply Hoare_nrm_BW_fix_logicv (DFS_scc_f g root) (fun _ base s => s=base)
    (fun u base _ s => scc_reachable_post g u base s) u base
  intro W ih u base
  change Hoare_nrm (fun s => s=base)
    (visit2 u ;; set_scc_id u root ;; repeat_break (scc_body g root u W) (fun _ => False)) _
  apply Hoare_nrm_bind _ (fun _ s => scc_reachable_post g u base s)
  · intro r a b he hb
    subst a
    intro x hx
    rcases (hb.1 x).mp hx with hx|rfl
    · exact Or.inl hx
    · exact Or.inr ⟨0,rfl⟩
  · intro _
    apply Hoare_nrm_bind _ (fun _ s => scc_reachable_post g u base s)
    · intro r a b ha hb x hx
      exact ha x (hb.2.2.2.2.2.1 ▸ hx)
    · intro _
      apply Hoare_nrm_repeat_break (scc_body g root u W) (fun _ s => scc_reachable_post g u base s)
      intro edges
      unfold scc_body
      apply Hoare_nrm_choice
      · apply Hoare_nrm_any_bind; intro e
        apply Hoare_nrm_any_bind; intro v
        apply Hoare_nrm_assumeS_bind
        apply Hoare_nrm_assumeS_bind
        apply Hoare_nrm_assumeS_bind
        apply Hoare_nrm_state_intro
        rintro a ⟨⟨⟨ha,he⟩,hv⟩,hstep⟩
        apply Hoare_nrm_bind _ (fun _ b => scc_reachable_post g v a b)
        · exact ih v a
        · intro _
          apply Hoare_nrm_ret
          intro b hb x hx
          rcases hb x hx with hx|hx
          · exact ha x hx
          · exact Or.inr (step_reachable_reachable u v x ⟨e,hstep⟩ hx)
      · apply Hoare_nrm_assumeS_bind
        apply Hoare_nrm_assertS_bind_intro
        apply Hoare_nrm_ret
        intro s hs
        exact hs.1

theorem marked_reachable {g:AdjGraph} {s:KSt}
    (hc:∀v,s.visited2 v → neighbor_visited g s v) {u v:Int}
    (hu:s.visited2 u) (hr:reachable g u v) : s.visited2 v := by
  induction hr using clos_refl_trans_induction_n1 with
  | hrefl x => exact hu
  | hstep x y z hxy hyz ih => exact hc y (ih hu) z hyz

theorem dfs_scc_reachable_marked {g:AdjGraph} {root u:Int} {base t:KSt} {r:Unit}
    (hc:∀x,base.visited2 x → neighbor_visited g base x)
    (hr:(dfs_scc g root u).nrm base r t) : ∀v,reachable g u v → t.visited2 v := by
  have hp := (dfs_scc_neighbor_visited g root u base).1 r base t rfl hr
  have hclosed : ∀x,t.visited2 x → neighbor_visited g t x := by
    intro x hx
    rcases hp.2.2.1 x hx with hbase|hnew
    · intro v hv; exact hp.2.1 v (hc x hbase v hv)
    · exact hnew
  intro v hv
  exact marked_reachable hclosed hp.1 hv
end
end Kosaraju
