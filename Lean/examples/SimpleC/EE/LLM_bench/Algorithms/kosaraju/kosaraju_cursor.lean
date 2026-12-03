import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_rel_lib
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option linter.unusedVariables false
noncomputable section

def finish_tail (g:AdjGraph) (u:Int) : program KSt Unit :=
  assertS (DFSFinishInv g) ;;
  assertS (fun s => s.timer=cardV g (fun v => s.finish v≠0)) ;;
  t <- get (fun s t => t=s.timer) ;; set_finish u t
def dfs_finish_iter (g:AdjGraph) (col:List Int) (u hi i:Int) : Nat → program KSt Unit
  | 0 => finish_tail g u
  | fuel+1 => if hi≤i then finish_tail g u else
    if_else (fun s => s.visited1 (Znth i col 0))
      (dfs_finish_iter g col u hi (i+1) fuel)
      (pre <- get (fun s pre => pre=s) ;;
       dfs_finish g (Znth i col 0) ;;
       assertS (fun s => DFSFinishInv g s ∧ s.visited1 (Znth i col 0) ∧ ∀x,pre.visited1 x → s.visited1 x) ;;
       dfs_finish_iter g col u hi (i+1) fuel)
def dfs_scc_iter (g:AdjGraph) (col:List Int) (root u hi i:Int) : Nat → program KSt Unit
  | 0 => MonadErr.ret ()
  | fuel+1 => if hi≤i then MonadErr.ret () else
    if_else (fun s => s.visited2 (Znth i col 0))
      (dfs_scc_iter g col root u hi (i+1) fuel)
      (dfs_scc g root (Znth i col 0) ;; dfs_scc_iter g col root u hi (i+1) fuel)
def dfs_finish_from (g:AdjGraph) (col row:List Int) (u i:Int) : program KSt Unit :=
  dfs_finish_iter g col u (csr_hi u row) i (csr_hi u row-i).toNat
def dfs_scc_from (g:AdjGraph) (col row:List Int) (root u i:Int) : program KSt Unit :=
  dfs_scc_iter g col root u (csr_hi u row) i (csr_hi u row-i).toNat
def dfs_finish_fromK (g:AdjGraph) (col row:List Int) (u i:Int) (_:Unit) := dfs_finish_from g col row u i
def dfs_scc_fromK (g:AdjGraph) (col row:List Int) (root u i:Int) (_:Unit) := dfs_scc_from g col row root u i

theorem dfs_scc_from_exit (g:AdjGraph) (col row:List Int) (root u i:Int)
    (h:csr_hi u row≤i) : dfs_scc_from g col row root u i=MonadErr.ret () := by
  unfold dfs_scc_from
  have hz : (csr_hi u row-i).toNat=0 := by omega
  rw [hz,dfs_scc_iter]
theorem dfs_finish_from_exit (g:AdjGraph) (col row:List Int) (u i:Int)
    (h:csr_hi u row≤i) : dfs_finish_from g col row u i=finish_tail g u := by
  unfold dfs_finish_from
  have hz : (csr_hi u row-i).toNat=0 := by omega
  rw [hz,dfs_finish_iter]
theorem dfs_scc_from_step (g:AdjGraph) (col row:List Int) (root u i:Int)
    (h:i<csr_hi u row) : dfs_scc_from g col row root u i=
    if_else (fun s => s.visited2 (Znth i col 0))
      (dfs_scc_from g col row root u (i+1))
      (dfs_scc g root (Znth i col 0) ;; dfs_scc_from g col row root u (i+1)) := by
  unfold dfs_scc_from
  have hn : (csr_hi u row-i).toNat=(csr_hi u row-(i+1)).toNat+1 := by omega
  rw [hn,dfs_scc_iter,if_neg (by omega)]
theorem dfs_finish_from_step (g:AdjGraph) (col row:List Int) (u i:Int)
    (h:i<csr_hi u row) : dfs_finish_from g col row u i=
    if_else (fun s => s.visited1 (Znth i col 0))
      (dfs_finish_from g col row u (i+1))
      (pre <- get (fun s pre => pre=s) ;;
       dfs_finish g (Znth i col 0) ;;
       assertS (fun s => DFSFinishInv g s ∧ s.visited1 (Znth i col 0) ∧ ∀x,pre.visited1 x → s.visited1 x) ;;
       dfs_finish_from g col row u (i+1)) := by
  unfold dfs_finish_from
  have hn : (csr_hi u row-i).toNat=(csr_hi u row-(i+1)).toNat+1 := by omega
  rw [hn,dfs_finish_iter,if_neg (by omega)]

end
end Kosaraju
