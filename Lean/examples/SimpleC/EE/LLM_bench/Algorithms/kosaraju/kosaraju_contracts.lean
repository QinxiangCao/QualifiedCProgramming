import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_cursor
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
noncomputable section

def mutually_reachable (g:AdjGraph) (u v:Int) : Prop := reachable g u v ∧ reachable g v u
def fin_values_in_int_range (fin:List Int) (n:Int) : Prop :=
  ∀v,0≤v ∧ v<n → 0≤Znth v fin 0 ∧ Znth v fin 0≤2147483647
def fin_order_prefix (fin vis:List Int) (clock n:Int) : Prop :=
  (0≤clock ∧ clock≤n) ∧ Zlength fin=n ∧ Zlength vis=n ∧
  (∀i,0≤i ∧ i<clock → 0≤Znth i fin 0 ∧ Znth i fin 0<n) ∧
  (∀i,clock≤i ∧ i<n → Znth i fin 0=0) ∧
  ∀v,0≤v ∧ v<n → (Znth v vis 0≠0 ↔ ∃i,(0≤i ∧ i<clock) ∧ Znth i fin 0=v)
def dfs1_finish_arrays_inv (g:AdjGraph) (vis fin:List Int) (clock:Int) : Prop :=
  0≤clock ∧ clock=count_nonzero fin ∧
  (∀u,adj_vvalid g u → Znth u vis 0=0 → Znth u fin 0=0) ∧
  ∀u,adj_vvalid g u → Znth u vis 0≠0 → 0≤Znth u fin 0 ∧ Znth u fin 0≤clock
def dfs1_phase1_state_ready (g:AdjGraph) (col row vis fin:List Int) (clock:Int) : Prop :=
  csr_wf1 g col row vis fin ∧ csr1_faithful g col row ∧ dfs1_finish_arrays_inv g vis fin clock
def dfs1_phase1_ready (g:AdjGraph) (col row vis fin:List Int) (clock u:Int) : Prop :=
  dfs1_phase1_state_ready g col row vis fin clock ∧ adj_vvalid g u ∧ Znth u vis 0=0 ∧
  (∀s,pre_dfs1 g col row vis fin clock s → ¬s.visited1 u ∧ vvalid g u) ∧
  fin_order_prefix fin vis clock g.adj_verts
def pre_dfs1_phase1 (g:AdjGraph) (col row vis fin:List Int) (clock u:Int) (s:KSt) : Prop :=
  pre_dfs1 g col row vis fin clock s ∧ dfs1_phase1_ready g col row vis fin clock u
def dfs1_phase1_result (g:AdjGraph) (u:Int) (entry s:KSt) : Prop :=
  DFSFinishInv g s ∧ s.visited1 u ∧ (∀v,entry.visited1 v → s.visited1 v) ∧
    ∀v,entry.visited1 v → s.finish v=entry.finish v
def dfs_finish_phase1_checked (g:AdjGraph) (col row vis fin:List Int) (clock u:Int) : program KSt Unit :=
  entry <- get (fun s entry => entry=s) ;;
  assertS (fun s => s=entry ∧ pre_dfs1_phase1 g col row vis fin clock u s) ;;
  dfs_finish g u ;; assertS (dfs1_phase1_result g u entry)
def phase1_sequence_refinement (g:AdjGraph) (col row vis fin vis0 fin0:List Int) (clock n u:Int) : Prop :=
  dfs1_sequence_state_ready g col row vis fin clock ∧ clock≤count_nonzero vis ∧
  safeExec (pre_dfs1_sequence g col row vis fin clock) (dfs_finish_schedule g u (n-u))
    (result_state (pre_dfs1_sequence_initial g col row vis0 fin0 n) (dfs_finish_schedule g 0 n))
def phase2_sequence_state_rep (g:AdjGraph) (fin vis1 vis2 sid:List Int) (clock n:Int) (s:KSt) : Prop :=
  pre_dfs1_sequence g [] [] vis1 fin clock s ∧ (∀v,0≤v ∧ v<n → Znth v vis1 0≠0) ∧
  (∀v,0≤v ∧ v<n → (s.visited2 v ↔ Znth v vis2 0≠0)) ∧
  ∀v,0≤v ∧ v<n → s.visited2 v → (s.scc_id v:Int)=Znth v sid 0
def phase2_sequence_final_post (g:AdjGraph) (_:Unit) (s:KSt) : Prop :=
  (∀v,adj_vvalid g v → s.visited2 v) ∧
  ∀u v,adj_vvalid g u → adj_vvalid g v → (s.scc_id u=s.scc_id v ↔ mutually_reachable g u v)
def order_init_prefix (n k:Int) (order:List Int) : Prop :=
  n≤Zlength order ∧ ∀i,0≤i ∧ i<k → Znth i order 0=i
def order_entries_in_range (n:Int) (order:List Int) : Prop :=
  ∀i,0≤i ∧ i<n → 0≤Znth i order 0 ∧ Znth i order 0<n
def list_prefix_no_dup (n:Int) (l:List Int) : Prop :=
  ∀i j,(0≤i ∧ i<n) → (0≤j ∧ j<n) → Znth i l 0=Znth j l 0 → i=j
def fin_sequence_covers_range (n:Int) (fin:List Int) : Prop :=
  ∀v,0≤v ∧ v<n → ∃i,(0≤i ∧ i<n) ∧ Znth i fin 0=v
def order_covers_range := fin_sequence_covers_range
def phase2_order_spec (fin order:List Int) (n:Int) : Prop :=
  Zlength fin=n ∧ fin_values_in_int_range fin n ∧ list_prefix_no_dup n fin ∧
  fin_sequence_covers_range n fin ∧
  (∀i,0≤i ∧ i<n → Znth i order 0=Znth (n-1-i) fin 0) ∧
  order_entries_in_range n order ∧ order_covers_range n order ∧ list_prefix_no_dup n order
def phase2_sequence_order_spec (fin order:List Int) (n:Int) : Prop :=
  Zlength fin=n ∧ Zlength order=n ∧ order=fin.reverse
def all_order_prefix_marked (n k:Int) (order vis:List Int) : Prop :=
  ∀i,0≤i ∧ i<k → Znth (Znth i order 0) vis 0≠0
def finish_sequence_position_before (fin:List Int) (n root c:Int) : Prop :=
  ∃rp cp,(0≤rp ∧ rp<n) ∧ (0≤cp ∧ cp<n) ∧ Znth rp fin 0=root ∧ Znth cp fin 0=c ∧ rp<cp
def phase1_order_graph (g:AdjGraph) (fin:List Int) (n:Int) : Prop :=
  ∀root v,(0≤root ∧ root<n) → (0≤v ∧ v<n) → reachable g root v → ¬reachable g v root →
    ∃c,(0≤c ∧ c<n) ∧ mutually_reachable g v c ∧ finish_sequence_position_before fin n root c
def sid_correct_on_marked (g:AdjGraph) (n:Int) (vis sid:List Int) : Prop :=
  (∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 → ∀v,(0≤v ∧ v<n) → Znth v vis 0≠0 →
    (Znth u sid 0=Znth v sid 0 → mutually_reachable g u v) ∧
    (mutually_reachable g u v → Znth u sid 0=Znth v sid 0)) ∧
  ∀u,(0≤u ∧ u<n) → Znth u vis 0≠0 → (0≤Znth u sid 0 ∧ Znth u sid 0<n) ∧
    Znth (Znth u sid 0) vis 0≠0 ∧ Znth (Znth u sid 0) sid 0=Znth u sid 0
def sid_labels_in_order_prefix (n k:Int) (order vis sid:List Int) : Prop :=
  ∀v,(0≤v ∧ v<n) → Znth v vis 0≠0 → ∃i,(0≤i ∧ i<k) ∧ Znth v sid 0=Znth i order 0
def phase2_prefix_complete (g:AdjGraph) (n k:Int) (order vis:List Int) : Prop :=
  ∀i w,(0≤i ∧ i<k) → (0≤w ∧ w<n) → mutually_reachable g (Znth i order 0) w → Znth w vis 0≠0
def dfs2_phase2_post (g:AdjGraph) (n:Int) (vis sid vis' sid':List Int) (root:Int) : Prop :=
  (∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w vis' 0≠0 ∧ Znth w sid' 0=Znth w sid 0) ∧
  (∀w,(0≤w ∧ w<n) → Znth w vis' 0≠0 → Znth w vis 0=0 →
    Znth w sid' 0=root ∧ mutually_reachable g root w) ∧
  ∀w,(0≤w ∧ w<n) → mutually_reachable g root w → Znth w vis' 0≠0
def phase2_sequence_residual_refinement (g:AdjGraph) (fin order vis1 vis2 sid:List Int) (clock n k:Int) : Prop :=
  Zlength fin=n ∧ Zlength order=n ∧ Zlength vis1=n ∧ Zlength vis2=n ∧ Zlength sid=n ∧
  (0≤clock ∧ clock≤n) ∧
  (∀i,(0≤i ∧ i<n) → Znth i order 0=Znth (n-1-i) fin 0) ∧
  order_entries_in_range n order ∧ (∀v,(0≤v ∧ v<n) → Znth v vis1 0≠0) ∧
  (0≤k ∧ k≤n) ∧ phase1_order_graph g fin n ∧ phase2_order_spec fin order n ∧
  all_order_prefix_marked n k order vis2 ∧ phase2_prefix_complete g n k order vis2 ∧
  sid_correct_on_marked g n vis2 sid ∧ sid_labels_in_order_prefix n k order vis2 sid ∧
  (k=n → ∀u,(0≤u ∧ u<n) → ∀v,(0≤v ∧ v<n) →
    (Znth u sid 0=Znth v sid 0 → mutually_reachable g u v) ∧
    (mutually_reachable g u v → Znth u sid 0=Znth v sid 0))
def dfs2_phase2_state (fin vis sid:List Int) (n:Int) : KSt :=
  ⟨0,fun v => if 0≤v ∧ v<n then (Znth v fin 0).toNat else 0,
    fun _ => True,fun v => (0≤v ∧ v<n) ∧ Znth v vis 0≠0,fun v => (Znth v sid 0).toNat,n.toNat⟩
def dfs2_high_level_post (g:AdjGraph) (col row vis sid vis' sid':List Int) (root u n:Int) : Prop :=
  g.adj_verts=n ∧ csr_wf2 g col row vis' sid' ∧ csr2_faithful g col row ∧
  (0≤root ∧ root<n) ∧ (0≤u ∧ u<n) ∧ Znth u vis' 0≠0 ∧
  ∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w vis' 0≠0
def dfs1_high_level_post (g:AdjGraph) (col row vis fin vis' fin':List Int) (u clock clock' n:Int) : Prop :=
  g.adj_verts=n ∧ csr_wf1 g col row vis' fin' ∧ csr1_faithful g col row ∧
  dfs1_phase1_ready g col row vis fin clock u ∧ dfs1_phase1_state_ready g col row vis' fin' clock' ∧
  (0≤u ∧ u<n) ∧ (0≤clock ∧ clock≤clock') ∧ clock≤count_nonzero vis ∧ clock'≤count_nonzero vis' ∧
  dfs1_timer_surplus_preserved vis vis' clock clock' ∧ fin_values_in_int_range fin n ∧
  fin_values_in_int_range fin' n ∧ Znth u vis' 0≠0 ∧
  (∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w vis' 0≠0) ∧
  ∀w,(0≤w ∧ w<n) → Znth w vis 0≠0 → Znth w fin' 0=Znth w fin 0
end
end Kosaraju
