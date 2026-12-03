import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_core
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
set_option linter.unusedVariables false
noncomputable section

def applyf {A B:Type} (f:A → B) (a:A) := f a
def m_of (row:List Int) : Int := Znth (Zlength row-1) row 0
def csr_lo (u:Int) (row:List Int) : Int := Znth u row 0
def csr_hi (u:Int) (row:List Int) : Int := Znth (u+1) row 0
def count_nonzero : List Int → Int
  | [] => 0
  | x::xs => (if x=0 then 0 else 1)+count_nonzero xs

def csr_wf1 (g:AdjGraph) (col row vis fin:List Int) : Prop :=
  AdjGraphValid g ∧ Zlength row=g.adj_verts+1 ∧ Zlength vis=g.adj_verts ∧
  Zlength fin=g.adj_verts ∧ m_of row=Zlength col ∧
  (∀u,adj_vvalid g u → 0≤csr_lo u row) ∧
  (∀u,adj_vvalid g u → csr_hi u row≤m_of row) ∧
  (∀j,0≤j ∧ j<m_of row → adj_vvalid g (Znth j col 0)) ∧
  (∀u,adj_vvalid g u → csr_lo u row≤csr_hi u row) ∧ m_of row≤2147483646
def csr_wf2 := csr_wf1
def csr_wf2_core (g:AdjGraph) (col row:List Int) : Prop :=
  AdjGraphValid g ∧ Zlength row=g.adj_verts+1 ∧ m_of row=Zlength col ∧
  (∀u,adj_vvalid g u → 0≤csr_lo u row) ∧
  (∀u,adj_vvalid g u → csr_hi u row≤m_of row) ∧
  (∀j,0≤j ∧ j<m_of row → adj_vvalid g (Znth j col 0)) ∧
  (∀u,adj_vvalid g u → csr_lo u row≤csr_hi u row) ∧ m_of row≤2147483646
def radj_col_particular (g:AdjGraph) (col:List Int) : Prop :=
  ∀j,0≤j ∧ j<Zlength col → adj_vvalid g (Znth j col 0)
def csr1_faithful (g:AdjGraph) (col row:List Int) : Prop :=
  ∀u v,adj_vvalid g u → adj_vvalid g v →
    (GraphLib.step g v u ↔ ∃j,(csr_lo u row≤j ∧ j<csr_hi u row) ∧ Znth j col 0=v)
def csr2_faithful (g:AdjGraph) (col row:List Int) : Prop :=
  ∀u v,adj_vvalid g u → adj_vvalid g v →
    (GraphLib.step g u v ↔ ∃j,(csr_lo u row≤j ∧ j<csr_hi u row) ∧ Znth j col 0=v)

def pre_dfs1 (g:AdjGraph) (col row vis fin:List Int) (clock:Int) (s:KSt) : Prop :=
  (∀u,adj_vvalid g u → (s.visited1 u ↔ Znth u vis 0≠0)) ∧
  (∀u,adj_vvalid g u → s.finish u=(Znth u fin 0).toNat) ∧ s.timer=clock.toNat ∧
  (∀u,¬adj_vvalid g u → ¬s.visited1 u) ∧ ∀u,¬adj_vvalid g u → s.finish u=0
def fin_sequence_rep (g:AdjGraph) (fin:List Int) (clock:Int) (s:KSt) : Prop :=
  (0≤clock ∧ clock≤g.adj_verts) ∧ Zlength fin=g.adj_verts ∧ s.timer=clock.toNat ∧
  (∀t,0≤t ∧ t<clock → adj_vvalid g (Znth t fin 0) ∧ s.finish (Znth t fin 0)=t.toNat+1) ∧
  (∀v,adj_vvalid g v → s.finish v≠0 → ∃t,(0≤t ∧ t<clock) ∧ Znth t fin 0=v) ∧
  ∀v,¬adj_vvalid g v → s.finish v=0
def pre_dfs1_sequence (g:AdjGraph) (col row vis fin:List Int) (clock:Int) (s:KSt) : Prop :=
  (∀v,adj_vvalid g v → (s.visited1 v ↔ Znth v vis 0≠0)) ∧
  (∀v,¬adj_vvalid g v → ¬s.visited1 v) ∧ fin_sequence_rep g fin clock s
def pre_dfs1_active_sequence (g:AdjGraph) (col row vis fin:List Int) (clock root:Int) (s:KSt) : Prop :=
  pre_dfs1_sequence g col row vis fin clock s
def pre_dfs1_sequence_initial (g:AdjGraph) (col row vis fin:List Int) (n:Int) (s:KSt) : Prop :=
  s=init_st ∧ pre_dfs1_sequence g col row vis fin 0 s ∧ Zlength vis=n ∧
    ∀v,0≤v ∧ v<n → Znth v vis 0=0
def dfs1_sequence_state_ready (g:AdjGraph) (col row vis fin:List Int) (clock:Int) : Prop :=
  csr_wf1 g col row vis fin ∧ csr1_faithful g col row ∧ 0≤clock ∧ clock≤g.adj_verts
def dfs1_sequence_extension (g:AdjGraph) (vis0 fin0:List Int) (clock0:Int)
    (vis1 fin1:List Int) (clock1 root:Int) : Prop :=
  (0≤clock0 ∧ clock0≤clock1 ∧ clock1≤g.adj_verts) ∧
  (∀v,adj_vvalid g v → Znth v vis0 0≠0 → Znth v vis1 0≠0) ∧ Znth root vis1 0≠0 ∧
  (∀t,0≤t ∧ t<clock0 → Znth t fin1 0=Znth t fin0 0) ∧
  ∀v,adj_vvalid g v → Znth v vis0 0≠0 → ∀t,clock0≤t ∧ t<clock1 → Znth t fin1 0≠v
def dfs1_finish_prefix_marked (fin vis:List Int) (clock n:Int) : Prop :=
  ∀t,0≤t ∧ t<clock → (0≤Znth t fin 0 ∧ Znth t fin 0<n) ∧ Znth (Znth t fin 0) vis 0≠0
def dfs1_root_not_in_finish_prefix (fin:List Int) (clock root:Int) : Prop :=
  ∀t,0≤t ∧ t<clock → Znth t fin 0≠root
def dfs1_active_sequence_extension (g:AdjGraph) (vis0 fin0:List Int) (clock0:Int)
    (vis1 fin1:List Int) (clock1 root:Int) : Prop :=
  dfs1_sequence_extension g vis0 fin0 clock0 vis1 fin1 clock1 root ∧ dfs1_root_not_in_finish_prefix fin1 clock1 root
def dfs1_timer_surplus_preserved (vis0 vis1:List Int) (clock0 clock1:Int) : Prop :=
  ∀spare,0≤spare → clock0+spare≤count_nonzero vis0 → clock1+spare≤count_nonzero vis1
def dfs1_active_timer_surplus (vis0 vis1:List Int) (clock0 clock1:Int) : Prop :=
  ∀spare,0≤spare → clock0+spare≤count_nonzero vis0 → clock1+spare+1≤count_nonzero vis1
def pre_dfs2 (g:AdjGraph) (col row vis sid:List Int) (root:Int) (s:KSt) : Prop :=
  (∀u,adj_vvalid g u → (s.visited2 u ↔ Znth u vis 0≠0)) ∧
  ∀u,adj_vvalid g u → s.scc_id u=(Znth u sid 0).toNat
end
end Kosaraju
