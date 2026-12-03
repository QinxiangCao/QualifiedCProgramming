import SimpleC.EE.LLM_bench.Algorithms.kosaraju.kosaraju_contracts
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
noncomputable section

def zrange_sum_Znth (lo hi:Int) (l:List Int) : Int :=
  SumLib.sum (fun i => lo≤i ∧ i<hi) (fun i => Znth i l 0)
def zrange_count_value (lo hi v:Int) (col:List Int) : Int :=
  SumLib.sum (fun i => lo≤i ∧ i<hi) (fun i => if Znth i col 0=v then 1 else 0)
def transpose_count_ready (n j:Int) (cnt:List Int) : Prop :=
  zrange_sum_Znth 0 n cnt=j ∧ ∀k,0≤k ∧ k<n → 0≤Znth k cnt 0
def transpose_prefix_inv (n m v sum_v:Int) (rr cnt:List Int) : Prop :=
  zrange_sum_Znth 0 n cnt=m ∧ sum_v=zrange_sum_Znth 0 v cnt ∧
  (∀k,0≤k ∧ k<n → 0≤Znth k cnt 0) ∧ ∀k,v≤k ∧ k<n → Znth k rr 0=Znth k cnt 0
def transpose_scatter_inv (n m j:Int) (col rr pos:List Int) : Prop :=
  (0≤j ∧ j≤m) ∧ n≤Zlength pos ∧
  (∀v,0≤v ∧ v<n → Znth v pos 0=Znth v rr 0+zrange_count_value 0 j v col) ∧
  ∀v,0≤v ∧ v<n → 0≤Znth v rr 0 ∧ Znth v rr 0+zrange_count_value 0 m v col≤m
def transpose_scatter_rows (n m:Int) (col rr:List Int) : Prop :=
  Zlength rr=n+1 ∧ m_of rr=m ∧
  (∀v,0≤v ∧ v<n → csr_hi v rr=Znth v rr 0+zrange_count_value 0 m v col) ∧
  ∀a b,(0≤a ∧ a<n) → (0≤b ∧ b<n) → a<b → csr_hi a rr≤csr_lo b rr
def transpose_scatter_contents (_g:AdjGraph) (n j:Int) (row col rr rc:List Int) : Prop :=
  (∀dst p,(0≤dst ∧ dst<n) → (csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 j dst col) →
    0≤Znth p rc 0 ∧ Znth p rc 0<n) ∧
  ∀dst src,(0≤dst ∧ dst<n) → (0≤src ∧ src<n) →
    ((∃p,(csr_lo dst rr≤p ∧ p<Znth dst rr 0+zrange_count_value 0 j dst col) ∧ Znth p rc 0=src) ↔
      ∃t,(0≤t ∧ t<j) ∧ (csr_lo src row≤t ∧ t<csr_hi src row) ∧ Znth t col 0=dst)
def transpose_count_values (n j:Int) (col cnt:List Int) : Prop :=
  ∀v,0≤v ∧ v<n → Znth v cnt 0=zrange_count_value 0 j v col
def transpose_prefix_offsets (n v:Int) (rr pos cnt:List Int) : Prop :=
  n≤Zlength rr ∧ n≤Zlength pos ∧
  (∀k,0≤k ∧ k<v → Znth k rr 0=zrange_sum_Znth 0 k cnt ∧ Znth k pos 0=zrange_sum_Znth 0 k cnt) ∧
  ∀k,v≤k ∧ k<n → Znth k rr 0=Znth k cnt 0
def csr_layout (g:AdjGraph) (col row:List Int) : Prop :=
  Zlength row=g.adj_verts+1 ∧ m_of row=Zlength col ∧ csr_lo 0 row=0 ∧
  (∀u,adj_vvalid g u → 0≤csr_lo u row ∧ csr_lo u row≤csr_hi u row ∧ csr_hi u row≤m_of row) ∧
  (∀u,0≤u ∧ u<g.adj_verts-1 → csr_hi u row≤csr_hi (u+1) row) ∧
  ∀j,0≤j ∧ j<m_of row → adj_vvalid g (Znth j col 0)
def transpose_spec (g:AdjGraph) (col row rc rr:List Int) (n:Int) : Prop :=
  g.adj_verts=n ∧ AdjGraphValid g ∧ m_of row=m_of rr ∧ csr2_faithful g col row ∧
  csr_layout g rc rr ∧ csr1_faithful g rc rr
end
end Kosaraju
