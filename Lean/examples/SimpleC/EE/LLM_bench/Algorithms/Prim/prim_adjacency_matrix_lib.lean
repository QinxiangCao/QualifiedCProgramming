import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
import GraphLib.examples.prim
import GraphLib.reachable.vpath
import MonadLib.StateRelMonad.safeexec_lib
import SumLib.ZRange
import Mathlib.Data.List.Dedup
namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib
namespace GraphMatrixPtr
export SimpleC.EE.QCP_demos_LLM.GraphMatrixPtr (store_graph row_rep)
end GraphMatrixPtr
open AUXLib GraphLib GraphLib.undirected.tree
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
abbrev V:=Int
abbrev E:=V×V
structure G where
  graph_weight:E→Int
  graph_vertices:List V
  graph_edges:List E
open G

def edge_connects (e:E) (u v:V):Prop := (e.1=u ∧ e.2=v) ∨ (e.1=v ∧ e.2=u)
def undirected_edge (u v:V):E := if u≤v then (u,v) else (v,u)
theorem undirected_edge_comm (u v:V):undirected_edge u v=undirected_edge v u:=by
  change Int at u v
  by_cases h:u≤v
  · by_cases k:v≤u
    · have he:u=v:=by omega
      rw[he]
    · simp only[undirected_edge,if_pos h,if_neg k]
  · have k:v≤u:=by omega
    simp only[undirected_edge,if_neg h,if_pos k]
theorem undirected_edge_connects (u v:V):edge_connects (undirected_edge u v) u v:=by
  unfold undirected_edge edge_connects
  split
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩
theorem undirected_edge_idempotent (u v:V):undirected_edge (undirected_edge u v).1 (undirected_edge u v).2=undirected_edge u v:=by
  change Int at u v
  by_cases h:u≤v
  · simp only[undirected_edge,if_pos h]
  · have k:v≤u:=by omega
    simp only[undirected_edge,if_neg h,if_pos k]
theorem undirected_edge_eq_cases (u v p i:V) (h:undirected_edge u v=undirected_edge p i):
    (u=p ∧ v=i) ∨ (u=i ∧ v=p):=by
  by_cases hu:u≤v <;> by_cases hp:p≤i
  · have hh:(u,v)=(p,i):=by simpa only[undirected_edge,if_pos hu,if_pos hp] using h
    exact Or.inl (Prod.mk.inj hh)
  · have hh:(u,v)=(i,p):=by simpa only[undirected_edge,if_pos hu,if_neg hp] using h
    exact Or.inr (Prod.mk.inj hh)
  · have hh:(v,u)=(p,i):=by simpa only[undirected_edge,if_neg hu,if_pos hp] using h
    exact Or.inr ⟨(Prod.mk.inj hh).2,(Prod.mk.inj hh).1⟩
  · have hh:(v,u)=(i,p):=by simpa only[undirected_edge,if_neg hu,if_neg hp] using h
    exact Or.inl ⟨(Prod.mk.inj hh).2,(Prod.mk.inj hh).1⟩

def default_edge:E:=(-1,-1)
def default_edge_list (n:Int):List E:=List.replicate n.toNat default_edge
def edge_src (_g:G) (e:E):V:=e.1
def edge_dst (_g:G) (e:E):V:=e.2
def edge_endpoints_valid (g:G) (e:E):Prop:=e.1∈g.graph_vertices ∧ e.2∈g.graph_vertices
def graph_step (g:G) (e:E) (x y:V):Prop:=e∈g.graph_edges ∧ edge_endpoints_valid g e ∧
  ((x=e.1 ∧ y=e.2) ∨ (x=e.2 ∧ y=e.1))
def graph_wf (g:G):Prop:=∀ e,e∈g.graph_edges → ∃u v,graph_step g e u v
instance graph_instance : Graph G V E:=⟨fun g v=>v∈g.graph_vertices,fun g e=>e∈g.graph_edges,graph_step⟩
instance gvalid_instance : GValid G:=⟨graph_wf⟩
instance stepvalid_instance : StepValid G V E where
  step_vvalid1:=by
    rintro g e x y ⟨he,⟨hu,hv⟩,⟨rfl,_⟩|⟨rfl,_⟩⟩ <;> assumption
  step_vvalid2:=by
    rintro g e x y ⟨he,⟨hu,hv⟩,⟨_,rfl⟩|⟨_,rfl⟩⟩ <;> assumption
  step_evalid:=fun _ _ _ _ h=>h.1
instance noempty_instance : NoEmptyEdge G V E:=⟨fun g e hg he=>hg e he⟩
instance undirected_instance : UndirectedGraph G V E where
  step_sym:=by
    rintro g e x y ⟨he,hv,hxy⟩
    refine ⟨he,hv,?_⟩
    rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact Or.inr ⟨hy,hx⟩
    · exact Or.inl ⟨hy,hx⟩
instance stepunique_instance : StepUniqueUndirected G V E where
  step_aux_unique_undirected:=by
    rintro g e x1 y1 x2 y2 hg ⟨_,_,h1⟩ ⟨_,_,h2⟩
    rcases h1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases h2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    <;> first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩
instance finite_instance : FiniteGraph G V E:=⟨G.graph_vertices,fun _ _ _ h=>h⟩
instance finiteE_instance : FiniteEGraph G V E:=⟨G.graph_edges,fun _ _ _ h=>h⟩
def valid_edges (g:G):List E:=g.graph_edges.dedup
instance elist_bijective_instance : EListBijective G V E where
  bijective_listE:=valid_edges
  bijective_listE_NoDup:=fun _ _=>List.nodup_dedup _
  bijective_edges:=fun _ _ _=>List.mem_dedup
instance edge_weight_instance : EdgeWeight G E:=⟨fun g e=>some (g.graph_weight e)⟩
structure PathData where
  path_vertices:List Int
  path_edges:List E
abbrev path_vertices:=PathData.path_vertices
abbrev path_edges:=PathData.path_edges
def path_valid_prop (g:G) (p:PathData):Prop:=p.path_vertices≠[] ∧ vpath_iff_epath_prop g p.path_vertices p.path_edges
private theorem head_eq (xs:List Int) (h:xs≠[]):some (xs.headD 0)=xs.head?:=by
  cases xs with
  | nil=>contradiction
  | cons x xs=>rfl
private theorem last_eq (xs:List Int) (h:xs≠[]):some (xs.getLastD 0)=ListLib.tl_error xs:=by
  unfold ListLib.tl_error AUXLib.tl_error
  rw[←List.getLast?_eq_getElem?,List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast h]
  rfl
instance path_instance : Path G V E PathData where
  path_valid:=path_valid_prop
  vertex_in_path:=path_vertices
  head:=fun p=>p.path_vertices.headD 0
  tail:=fun p=>p.path_vertices.getLastD 0
  edge_in_path:=path_edges
  head_valid:=fun _ _ h=>head_eq _ h.1
  tail_valid:=fun _ _ h=>last_eq _ h.1
  vpath_iff_epath:=fun _ _ h=>h.2
private theorem coh_nil (g:G) (v:Int):vpath_iff_epath_prop g [v] []:=by
  constructor
  · rfl
  · intro n u v e hn
    simp only[List.length_nil] at hn
    omega
private theorem coh_cons (g:G) (u v:Int) (vs:List Int) (e:E) (es:List E):
    vpath_iff_epath_prop g (u::v::vs) (e::es) ↔ step_aux g e u v ∧ vpath_iff_epath_prop g (v::vs) es:=by
  constructor
  · intro h
    refine ⟨h.2 0 u v e (by simp only[List.length_cons];omega) rfl rfl rfl,?_⟩
    constructor
    · have hh:=h.1;simp only[List.length_cons] at hh ⊢;omega
    · intro n x y f hn hf hx hy
      exact h.2 (n+1) x y f (by simp only[List.length_cons];omega) hf hx hy
  · rintro ⟨hs,h⟩
    constructor
    · have hh:=h.1;simp only[List.length_cons] at hh ⊢;omega
    · intro n x y f hn hf hx hy
      cases n with
      | zero=>
        simp only[Nat.zero_add,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at hf hx hy
        subst f;subst x;subst y
        exact hs
      | succ n=>
        exact h.2 n x y f (by simp only[List.length_cons] at hn;omega) hf hx hy
instance empty_path_instance : EmptyPath G V E PathData path_instance where
  empty_path:=fun v=>⟨[v],[]⟩
  empty_path_valid:=fun g v=>⟨List.cons_ne_nil _ _,coh_nil g v⟩
  empty_path_vertex:=fun _=>rfl
instance single_path_instance : SinglePath G V E PathData path_instance where
  single_path:=fun u v e=>⟨[u,v],[e]⟩
  single_path_valid:=fun g u v e h=>⟨List.cons_ne_nil _ _,(coh_cons g u v [] e []).mpr ⟨h,coh_nil g v⟩⟩
  single_path_vertex:=fun _ _ _=>rfl
  single_path_edge:=fun _ _ _=>rfl
def concat_path_data (a b:PathData):PathData:=⟨a.path_vertices++b.path_vertices.tail,a.path_edges++b.path_edges⟩
private theorem coh_append (g:G) (vs ws:List Int) (es fs:List E)
    (hv:vs≠[]) (hw:ws≠[]) (ha:vpath_iff_epath_prop g vs es) (hb:vpath_iff_epath_prop g ws fs)
    (he:vs.getLastD 0=ws.headD 0):vpath_iff_epath_prop g (vs++ws.tail) (es++fs):=by
  induction es generalizing vs with
  | nil=>
    cases vs with
    | nil=>contradiction
    | cons v vs=>
      have hh:=ha.1
      simp only[List.length_cons,List.length_nil] at hh
      have hn:vs=[]:=List.length_eq_zero_iff.mp (by omega)
      subst vs
      cases ws with
      | nil=>contradiction
      | cons w ws=>
        change v=w at he
        subst w
        exact hb
  | cons e es ih=>
    cases vs with
    | nil=>contradiction
    | cons u vs=>
      cases vs with
      | nil=>
        have hh:=ha.1
        simp only[List.length_cons,List.length_nil] at hh
        omega
      | cons v vs=>
        have hc:=(coh_cons g u v vs e es).mp ha
        change vpath_iff_epath_prop g (u::(v::vs)++ws.tail) (e::(es++fs))
        apply (coh_cons g u v (vs++ws.tail) e (es++fs)).mpr
        refine ⟨hc.1,ih (v::vs) (List.cons_ne_nil _ _) hc.2 ?_⟩
        exact he
instance concat_path_instance : ConcatPath G V E PathData path_instance where
  concat_path:=concat_path_data
  concat_path_valid:=by
    intro g a b ha hb he
    refine ⟨?_,coh_append g a.path_vertices b.path_vertices a.path_edges b.path_edges ha.1 hb.1 ha.2 hb.2 he⟩
    exact List.append_ne_nil_of_left_ne_nil ha.1 _
  concat_path_vertex:=fun _ _=>rfl
  concat_path_edge:=fun _ _=>rfl
def destruct_path_1n (_g:G) (p:PathData) (_h:path_valid_prop _g p):@PathConsView PathData E V:=
  match p.path_edges with
  | []=>.DestructBase1n (p.path_vertices.headD 0)
  | e::es=>.DestructStep1n ⟨p.path_vertices.tail,es⟩ (p.path_vertices.headD 0) (p.path_vertices.tail.headD 0) e
instance destruct1n_path_instance : Destruct1nPath G V E PathData path_instance empty_path_instance single_path_instance concat_path_instance where
  destruct_1n_path:=destruct_path_1n
  destruct_1n_spec:=by
    intro g p hp
    rcases p with ⟨vs,es⟩
    have hlen:=hp.2.1
    cases es with
    | nil=>
      cases vs with
      | nil=>exact (hp.1 rfl).elim
      | cons v vs=>
        change (v::vs).length=0+1 at hlen
        have hn:vs=[]:=List.length_eq_zero_iff.mp (by simp only[List.length_cons] at hlen;omega)
        subst vs
        rfl
    | cons e es=>
      cases vs with
      | nil=>exact (hp.1 rfl).elim
      | cons u vs=>
        cases vs with
        | nil=>
          change 1=es.length+1+1 at hlen
          omega
        | cons v vs=>
          have hc:=(coh_cons g u v vs e es).mp hp.2
          exact ⟨⟨List.cons_ne_nil _ _,hc.2⟩,rfl,hc.1,rfl⟩
abbrev P:=PathData
instance tree_instance : Tree G V E P where
  tree:=fun g=>connected g ∧ ¬∃ u p,p≠[] ∧ is_simple_epath (P:=P) g u p u
  tree_connected:=fun _ h=>h.1
  tree_no_curcuit:=fun _ h=>h.2
  tree_decide:=fun _ hc ha=>⟨hc,ha⟩
structure St where
  graph_in_state:G
def empty_graph_of (g:G) (src:V):G:=⟨g.graph_weight,[src],[]⟩
def initSt (g:G) (src:V):St:=⟨empty_graph_of g src⟩
def initStPred (g:G) (src:V):St→Prop:=fun s=>s=initSt g src
structure PrimEnv (g:G) (src:V):Prop where
  prim_graph_valid:gvalid g
  prim_src_valid:vvalid g src
  prim_connected:connected g


open MaxMinLib MonadLib.StateRelMonad SimpleC.SL.IntLib
noncomputable instance vlist_bijective_instance : VListBijective G V E:=finite_graph_vlist_bijective G V E
noncomputable def state_vertex_count (s:St):Int:=Zlength (bijective_listV s.graph_in_state)
def prim_state_is (s0:St):St→Prop:=fun s=>s=s0
def prim_state_graph_matches (g:G):St→Prop:=fun s=>s.graph_in_state=g
noncomputable def return_is_mst (g rg:G):Prop:=is_mst (P:=P) g rg
def growing_subgraph_state (g:G) (s:St):Prop:=gvalid s.graph_in_state ∧ connected s.graph_in_state ∧
  subgraph2 s.graph_in_state g ∧ ∀ e,s.graph_in_state.graph_weight e=g.graph_weight e
def visited_matches_state (g:G) (s:St) (visited:List Int):Prop:=
  ∀ v,v∈g.graph_vertices → (Znth v visited 0≠0 ↔ vvalid s.graph_in_state v)
def selected_edges_range_state (g:G) (src:V) (s:St) (edge_parent:List E):Prop:=
  ∀ v,v∈g.graph_vertices → v≠src → vvalid s.graph_in_state v → Znth v edge_parent default_edge∈g.graph_edges
def selected_edges_exact_state (g:G) (src:V) (s:St) (edge_parent:List E):Prop:=
  ∀ e,evalid s.graph_in_state e ↔ ∃v,v∈g.graph_vertices ∧ v≠src ∧ vvalid s.graph_in_state v ∧ e=Znth v edge_parent default_edge
def selected_edges_match_state (g:G) (src:V) (s:St) (edge_parent:List E):Prop:=
  vvalid s.graph_in_state src ∧ selected_edges_range_state g src s edge_parent ∧ selected_edges_exact_state g src s edge_parent

def is_cut_edge (g:G) (s:St) (e:E):Prop:=∃ u v,vvalid s.graph_in_state u ∧ ¬vvalid s.graph_in_state v ∧ step_aux g e u v
def get_min_cut_edge (g:G):program St E:=get (fun s e=>min_object_of_subset Z_op_le (is_cut_edge g s) (weight g) e)
def add_to_mst (u v:V) (e:E):program St Unit:=update (fun s t=>addEdge s.graph_in_state t.graph_in_state u v e)
def Prim_body (g:G):program St Unit:=
  MonadLib.StateRelMonad.bind (get_min_cut_edge g) (fun e=>MonadLib.StateRelMonad.bind (get (fun (s:St) (uv:V×V)=>vvalid s.graph_in_state uv.1 ∧ ¬vvalid s.graph_in_state uv.2 ∧ step_aux g e uv.1 uv.2)) (fun uv=>add_to_mst uv.1 uv.2 e))
noncomputable def Prim2 (g:G):program St Unit:=range_iter 0 (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) ()
noncomputable def Prim2_loop (g:G) (i:Int):program St Unit:=range_iter i (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) ()
def matrix_index_valid (n u v:Int):Prop:=(0≤u ∧ u<n) ∧ (0≤v ∧ v<n)
def matrix_entry (matrix:List (List Int)) (u v:V):Int:=Znth v (Znth u matrix []) 0
def adjacency_matrix_shape (n:Int) (matrix:List (List Int)):Prop:=Zlength matrix=n ∧ ∀u,0≤u ∧ u<n → Zlength (Znth u matrix [])=n
def adjacency_matrix_model (n:Int) (matrix:List (List Int)) (g:G) (inf:Int):Prop:=
  adjacency_matrix_shape n matrix ∧
  (∀v,v∈g.graph_vertices ↔ v∈SumLib.Zrange 0 n) ∧
  (∀u v,(0≤u ∧ u<n) → (0≤v ∧ v<n) → matrix_entry matrix u v=inf ∨ (0≤matrix_entry matrix u v ∧ matrix_entry matrix u v<inf)) ∧
  graph_wf g ∧
  (∀e,e∈g.graph_edges → matrix_index_valid n (edge_src g e) (edge_dst g e) ∧
    g.graph_weight e=matrix_entry matrix (edge_src g e) (edge_dst g e) ∧
    g.graph_weight e=matrix_entry matrix (edge_dst g e) (edge_src g e) ∧ g.graph_weight e≠inf) ∧
  (∀u v,(0≤u ∧ u<n) → (0≤v ∧ v<n) → matrix_entry matrix u v≠inf →
    undirected_edge u v∈g.graph_edges ∧ graph_step g (undirected_edge u v) u v ∧
    g.graph_weight (undirected_edge u v)=matrix_entry matrix u v)
def prim_adjacency_matrix_graph_model (n:Int) (g:G) (inf:Int) (matrix:List (List Int)):Prop:=adjacency_matrix_model n matrix g inf
def graph_total_weight (g:G):Int:=((valid_edges g).map g.graph_weight).sum
def prim_result_weight (rg:G) (answer:Int):Prop:=answer=graph_total_weight rg
def prim_input_weight_bound (n inf:Int):Prop:=0≤inf ∧ n*inf≤INT64_MAX
def prim_result_weight_in_int64_range (rg:G):Prop:=INT64_MIN≤graph_total_weight rg ∧ graph_total_weight rg≤INT64_MAX
def lowcost_prefix_sum (i:Int) (lowcost:List Int):Int:=((SumLib.Zrange 0 i).map (fun v=>Znth v lowcost 0)).sum
def lowcost_vertex_sum (vs:List V) (lowcost:List Int):Int:=(vs.map (fun v=>Znth v lowcost 0)).sum
noncomputable def lowcost_state_sum (s:St) (lowcost:List Int):Int:=lowcost_vertex_sum (bijective_listV s.graph_in_state) lowcost
def lowcost_sum_matches_state (s:St) (lowcost:List Int):Prop:=lowcost_state_sum s lowcost=graph_total_weight s.graph_in_state ∧
  ∀i,(0≤i ∧ i<Zlength lowcost) → INT64_MIN≤lowcost_prefix_sum i lowcost+Znth i lowcost 0 ∧ lowcost_prefix_sum i lowcost+Znth i lowcost 0≤INT64_MAX
def lowcost_values_in_range (inf:Int) (lowcost:List Int):Prop:=∀i,(0≤i ∧ i<Zlength lowcost) → 0≤Znth i lowcost 0 ∧ Znth i lowcost 0≤inf
def is_cut_edge_to_vertex (g:G) (s:St) (v:V) (e:E):Prop:=¬vvalid s.graph_in_state v ∧ (edge_src g e=v ∨ edge_dst g e=v) ∧ is_cut_edge g s e
def is_min_cut_edge_to_vertex (g:G) (s:St) (v:V) (e:E):Prop:=min_object_of_subset Z_op_le (is_cut_edge_to_vertex g s v) (weight g) e
def vertex_has_parent_edge (g:G) (s:St) (lowcost:List Int) (edge_parent:List E) (inf:Int) (v:V):Prop:=
  let e:=Znth v edge_parent default_edge
  e∈g.graph_edges ∧ Znth v lowcost 0<inf ∧ is_min_cut_edge_to_vertex g s v e ∧ weight g e=some (Znth v lowcost 0)
def lowcost_parent_match (g:G) (s:St) (lowcost:List Int) (edge_parent:List E) (inf:Int):Prop:=
  (∀v,v∈g.graph_vertices → (0≤v ∧ v<Zlength lowcost) ∧ (0≤v ∧ v<Zlength edge_parent)) ∧
  ∀v,v∈g.graph_vertices → ¬vvalid s.graph_in_state v →
    vertex_has_parent_edge g s lowcost edge_parent inf v ∨ ((∀e,¬is_cut_edge_to_vertex g s v e) ∧ Znth v lowcost 0=inf)

theorem empty_graph_valid_of (g:G) (src:V):gvalid (empty_graph_of g src):=by
  intro e he
  exact False.elim (List.not_mem_nil he)
theorem initSt_vvalid (g:G) (src v:V):vvalid (initSt g src).graph_in_state v ↔ v=src:=by
  change v∈[src] ↔ v=src
  exact List.mem_singleton
theorem initSt_growing_subgraph_state (g:G) (src:V) (h:PrimEnv g src):growing_subgraph_state g (initSt g src):=by
  refine ⟨empty_graph_valid_of g src,?_,?_,fun _=>rfl⟩
  · intro x y hx hy
    have hx':x=src:=(initSt_vvalid g src x).mp hx
    have hy':y=src:=(initSt_vvalid g src y).mp hy
    subst x;subst y
    exact ⟨0,rfl⟩
  · constructor
    · intro x hx
      have he:=(initSt_vvalid g src x).mp hx
      exact he ▸ h.prim_src_valid
    · intro x y e he
      exact False.elim (List.not_mem_nil he.1)
theorem initStPred_Prim2_to_loop0 (g:G) (src:V) (X:Unit→St→Prop)
    (h:safeExec (initStPred g src) (Prim2 g) X):safeExec (prim_state_is (initSt g src)) (Prim2_loop g 0) X:=h


def add_edge_graph (g:G) (u v:V) (e:E):G:=⟨g.graph_weight,u::v::g.graph_vertices,e::g.graph_edges⟩
def remove_edge_graph (g:G) (e:E):G:=⟨g.graph_weight,g.graph_vertices,g.graph_edges.filter (fun a=>a≠e)⟩
def candidate_vertex (g:G) (s:St) (lowcost:List Int) (edge_parent:List E) (inf:Int) (v:V):Prop:=
  v∈g.graph_vertices ∧ ¬vvalid s.graph_in_state v ∧ vertex_has_parent_edge g s lowcost edge_parent inf v
def candidate_vertex_exists_in_range (n:Int) (g:G) (s:St) (lowcost:List Int) (edge_parent:List E) (inf:Int):Prop:=
  ∃v,v∈SumLib.Zrange 0 n ∧ candidate_vertex g s lowcost edge_parent inf v
def min_vertex_in_range (g:G) (s:St) (j inf:Int) (minIndex:V) (lowcost:List Int) (edge_parent:List E):Prop:=
  (minIndex = -1 ∧ ∀v,v∈SumLib.Zrange 0 j → ¬candidate_vertex g s lowcost edge_parent inf v) ∨
  (candidate_vertex g s lowcost edge_parent inf minIndex ∧ minIndex∈SumLib.Zrange 0 j ∧
    ∀v,v∈SumLib.Zrange 0 j → candidate_vertex g s lowcost edge_parent inf v → Znth minIndex lowcost 0≤Znth v lowcost 0)
def selected_parent_edge_is_min_cut_edge (g:G) (s:St) (edge_parent:List E) (minIndex:V):Prop:=
  min_object_of_subset Z_op_le (is_cut_edge g s) (weight g) (Znth minIndex edge_parent default_edge)
def selected_parent_pair (g:G) (s:St) (edge_parent:List E) (minIndex u v:V):Prop:=
  let e:=Znth minIndex edge_parent default_edge
  v=minIndex ∧ vvalid s.graph_in_state u ∧ ¬vvalid s.graph_in_state v ∧ step_aux g e u v
def selected_parent_add_to_mst (g:G) (s t:St) (edge_parent:List E) (minIndex:V):Prop:=
  ∃u v,selected_parent_pair g s edge_parent minIndex u v ∧ addEdge s.graph_in_state t.graph_in_state u v (Znth minIndex edge_parent default_edge) ∧
    t.graph_in_state=add_edge_graph s.graph_in_state u v (Znth minIndex edge_parent default_edge)
def scan_one_matrix_neighbor_update (g:G) (matrix:List (List Int)) (inf:Int) (s:St) (from_v v:V)
    (lowcost_in:List Int) (edge_parent_in:List E) (lowcost_out:List Int) (edge_parent_out:List E):Prop:=
  ((¬vvalid s.graph_in_state v ∧ matrix_entry matrix from_v v≠inf ∧ matrix_entry matrix from_v v<Znth v lowcost_in 0 ∧
    graph_step g (undirected_edge from_v v) from_v v ∧ weight g (undirected_edge from_v v)=some (matrix_entry matrix from_v v) ∧
    lowcost_out=replace_Znth v (matrix_entry matrix from_v v) lowcost_in ∧ edge_parent_out=replace_Znth v (undirected_edge from_v v) edge_parent_in) ∨
   ((vvalid s.graph_in_state v ∨ matrix_entry matrix from_v v=inf ∨ Znth v lowcost_in 0≤matrix_entry matrix from_v v) ∧
    lowcost_out=lowcost_in ∧ edge_parent_out=edge_parent_in))
def matrix_row_edge_for_vertex (g:G) (s:St) (from_v v:V) (e:E):Prop:=is_cut_edge_to_vertex g s v e ∧ (edge_src g e=from_v ∨ edge_dst g e=from_v)
def add_matrix_row_edge_for_vertex (g:G) (s:St) (from_v cur:V) (edge_for_vertex:V→E→Prop) (v:V) (e:E):Prop:=
  edge_for_vertex v e ∨ (v=cur ∧ matrix_row_edge_for_vertex g s from_v v e)
inductive scan_matrix_row_update (g:G) (matrix:List (List Int)) (inf:Int) (s:St) (from_v:V):
    List V→List Int→List E→List Int→List E→Prop where
  | nil (cost:List Int) (parent:List E):scan_matrix_row_update g matrix inf s from_v [] cost parent cost parent
  | cons (v:V) (rest:List V) (cost0:List Int) (parent0:List E) (cost1:List Int) (parent1:List E) (cost2:List Int) (parent2:List E):
      scan_one_matrix_neighbor_update g matrix inf s from_v v cost0 parent0 cost1 parent1 →
      scan_matrix_row_update g matrix inf s from_v rest cost1 parent1 cost2 parent2 →
      scan_matrix_row_update g matrix inf s from_v (v::rest) cost0 parent0 cost2 parent2
def scan_matrix_row_prefix_update (g:G) (matrix:List (List Int)) (inf:Int) (s:St) (from_v:V) (j:Int)
    (cost0:List Int) (parent0:List E) (cost1:List Int) (parent1:List E):Prop:=
  scan_matrix_row_update g matrix inf s from_v (SumLib.Zrange 0 j) cost0 parent0 cost1 parent1
def scan_matrix_row_full_update (n:Int) (g:G) (matrix:List (List Int)) (inf:Int) (s:St) (from_v:V)
    (cost0:List Int) (parent0:List E) (cost1:List Int) (parent1:List E):Prop:=
  scan_matrix_row_prefix_update g matrix inf s from_v n cost0 parent0 cost1 parent1

theorem scan_matrix_row_update_lengths (g:G) (matrix:List (List Int)) (inf:Int) (s:St) (from_v:V)
    (scanned:List V) (cost0:List Int) (parent0:List E) (cost1:List Int) (parent1:List E)
    (h:scan_matrix_row_update g matrix inf s from_v scanned cost0 parent0 cost1 parent1):
    Zlength cost1=Zlength cost0 ∧ Zlength parent1=Zlength parent0:=by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons v rest c0 p0 c1 p1 c2 p2 hstep hrest ih =>
    rcases hstep with ⟨_,_,_,_,_,hc,hp⟩|⟨_,hc,hp⟩
    · rw[hc,Zlength_replace_Znth] at ih
      rw[hp,Zlength_replace_Znth] at ih
      exact ih
    · rw[hc,hp] at ih
      exact ih


theorem initSt_vertices (g:G) (src:V):bijective_listV (initSt g src).graph_in_state=[src]:=by
  have hn:=bijective_listV_NoDup (initSt g src).graph_in_state (empty_graph_valid_of g src)
  have hp:(bijective_listV (initSt g src).graph_in_state).Perm [src]:=by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_singleton src)).mpr
    intro v
    exact (bijective_vertices (initSt g src).graph_in_state (empty_graph_valid_of g src) v).trans
      ((initSt_vvalid g src v).trans List.mem_singleton.symm)
  exact List.perm_singleton.mp hp

theorem initSt_state_vertex_count (g:G) (src:V):state_vertex_count (initSt g src)=1:=by
  unfold state_vertex_count
  rw[initSt_vertices]
  rfl

theorem initSt_selected_edges_match_state (g:G) (src:V) (parents:List E):
    selected_edges_match_state g src (initSt g src) parents:=by
  refine ⟨(initSt_vvalid g src src).mpr rfl,?_,?_⟩
  · intro v hv hne hs
    exact False.elim (hne ((initSt_vvalid g src v).mp hs))
  · intro e
    constructor
    · intro he
      exact False.elim (List.not_mem_nil he)
    · rintro ⟨v,hv,hne,hs,_⟩
      exact False.elim (hne ((initSt_vvalid g src v).mp hs))

theorem adjacency_matrix_vertex_in_graph (n:Int) (m:List (List Int)) (g:G) (inf v:Int)
    (h:adjacency_matrix_model n m g inf) (hv:0≤v ∧ v<n):v∈g.graph_vertices:=
  (h.2.1 v).mpr ((SumLib.In_Zrange 0 n v).mp hv)

theorem adjacency_matrix_vertex_bounds (n:Int) (m:List (List Int)) (g:G) (inf v:Int)
    (h:adjacency_matrix_model n m g inf) (hv:v∈g.graph_vertices):0≤v ∧ v<n:=
  (SumLib.In_Zrange 0 n v).mpr ((h.2.1 v).mp hv)

theorem range_snoc (j:Int) (hj:0≤j):SumLib.Zrange 0 (j+1)=SumLib.Zrange 0 j++[j]:=by
  unfold SumLib.Zrange
  rw[show (j+1-0).toNat=j.toNat+1 by omega,show (j-0).toNat=j.toNat by omega,
    SumLib.Zrange_aux_app]
  simp only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hj,Int.zero_add,SumLib.Zrange_aux,List.append_nil]

theorem lowcost_prefix_sum_snoc (j:Int) (cost:List Int) (hj:0≤j):
    lowcost_prefix_sum (j+1) cost=lowcost_prefix_sum j cost+Znth j cost 0:=by
  unfold lowcost_prefix_sum
  rw[range_snoc j hj,List.map_append,List.sum_append]
  simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]

theorem init_lowcost_values_in_range (n inf:Int) (hi:0≤inf) (hn:0<n):
    lowcost_values_in_range inf (replace_Znth 0 0 (repeat_Z inf n)):=by
  intro i hb
  have hl:Zlength (repeat_Z inf n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  rw[Zlength_replace_Znth,hl] at hb
  by_cases he:i=0
  · subst i
    rw[Znth_replace_Znth_Same 0 _ 0 0 (by rw[hl];omega)]
    exact ⟨by omega,hi⟩
  · rw[Znth_replace_Znth_Diff 0 _ 0 i 0 (by rw[hl];omega) (by rw[hl];exact hb) (Ne.symm he)]
    unfold repeat_Z
    rw[Znth_repeat_lt 0 n.toNat i inf (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg (le_of_lt hn)] using hb)]
    exact ⟨hi,le_refl _⟩

theorem initSt_visited_matches_state_zero_repeat (n:Int) (m:List (List Int)) (g:G) (inf src:Int)
    (hm:adjacency_matrix_model n m g inf) (hs:src=0):
    visited_matches_state g (initSt g src) (replace_Znth src 1 (List.replicate n.toNat 0)):=by
  subst src
  intro v hv
  have hb:=adjacency_matrix_vertex_bounds n m g inf v hm hv
  have hl:Zlength (List.replicate n.toNat (0:Int))=n:=by simp only[Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  rw[initSt_vvalid]
  by_cases he:v=0
  · subst v
    rw[Znth_replace_Znth_Same 0 _ 0 1 (by rw[hl];omega)]
    exact ⟨fun _=>rfl,fun _=>by omega⟩
  · rw[Znth_replace_Znth_Diff 0 _ 0 v 1 (by rw[hl];omega) (by rw[hl];exact hb) (Ne.symm he),Znth_repeat]
    exact ⟨fun h=>False.elim (h rfl),fun h=>False.elim (he h)⟩

theorem min_vertex_in_range_empty (g:G) (s:St) (inf:Int) (cost:List Int) (parent:List E):
    min_vertex_in_range g s 0 inf (-1) cost parent:=by
  refine Or.inl ⟨rfl,?_⟩
  intro v hv
  have h:=(SumLib.In_Zrange 0 0 v).mpr hv
  omega

theorem min_vertex_in_range_not_minus_one (n:Int) (g:G) (s:St) (inf idx:Int) (cost:List Int) (parent:List E)
    (hc:candidate_vertex_exists_in_range n g s cost parent inf)
    (hm:min_vertex_in_range g s n inf idx cost parent):idx≠ -1:=by
  rcases hm with ⟨_,hno⟩|⟨_,hi,_⟩
  · rcases hc with ⟨v,hv,hc⟩
    exact False.elim (hno v hv hc)
  · have hb:=(SumLib.In_Zrange 0 n idx).mpr hi
    omega

theorem scan_one_matrix_neighbor_update_take (n:Int) (g:G) (m:List (List Int)) (inf:Int) (s:St)
    (u v:Int) (cost:List Int) (parent:List E) (hm:adjacency_matrix_model n m g inf)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n) (hs:¬vvalid s.graph_in_state v)
    (hne:matrix_entry m u v≠inf) (hlt:matrix_entry m u v<Znth v cost 0):
    scan_one_matrix_neighbor_update g m inf s u v cost parent
      (replace_Znth v (matrix_entry m u v) cost) (replace_Znth v (undirected_edge u v) parent):=by
  have h:=hm.2.2.2.2.2 u v hu hv hne
  refine Or.inl ⟨hs,hne,hlt,h.2.1,?_,rfl,rfl⟩
  change some (g.graph_weight (undirected_edge u v))=some (matrix_entry m u v)
  rw[h.2.2]

theorem scan_one_matrix_neighbor_update_skip (g:G) (m:List (List Int)) (inf:Int) (s:St)
    (u v:Int) (cost:List Int) (parent:List E)
    (h:vvalid s.graph_in_state v ∨ matrix_entry m u v=inf ∨ Znth v cost 0≤matrix_entry m u v):
    scan_one_matrix_neighbor_update g m inf s u v cost parent cost parent:=Or.inr ⟨h,rfl,rfl⟩

theorem scan_matrix_row_update_append (g:G) (m:List (List Int)) (inf:Int) (s:St) (u:Int)
    (xs ys:List V) (c0 c1 c2:List Int) (p0 p1 p2:List E)
    (h1:scan_matrix_row_update g m inf s u xs c0 p0 c1 p1)
    (h2:scan_matrix_row_update g m inf s u ys c1 p1 c2 p2):
    scan_matrix_row_update g m inf s u (xs++ys) c0 p0 c2 p2:=by
  induction h1 with
  | nil => exact h2
  | cons v rest ca pa cb pb cc pc ht hr ih =>
    exact scan_matrix_row_update.cons v (rest++ys) ca pa cb pb c2 p2 ht (ih h2)

theorem scan_matrix_row_prefix_update_zero (g:G) (m:List (List Int)) (inf:Int) (s:St) (u:Int)
    (cost:List Int) (parent:List E):scan_matrix_row_prefix_update g m inf s u 0 cost parent cost parent:=
  scan_matrix_row_update.nil cost parent

theorem scan_matrix_row_prefix_update_snoc (g:G) (m:List (List Int)) (inf:Int) (s:St) (u j:Int)
    (c0:List Int) (p0:List E) (c1:List Int) (p1:List E) (c2:List Int) (p2:List E)
    (hj:0≤j) (h1:scan_matrix_row_prefix_update g m inf s u j c0 p0 c1 p1)
    (h2:scan_one_matrix_neighbor_update g m inf s u j c1 p1 c2 p2):
    scan_matrix_row_prefix_update g m inf s u (j+1) c0 p0 c2 p2:=by
  unfold scan_matrix_row_prefix_update
  rw[range_snoc j hj]
  exact scan_matrix_row_update_append g m inf s u _ _ c0 c1 c2 p0 p1 p2 h1
    (scan_matrix_row_update.cons j [] c1 p1 c2 p2 c2 p2 h2 (scan_matrix_row_update.nil c2 p2))


theorem range_aux_length (n:Nat) (lo:Int):(SumLib.Zrange_aux lo n).length=n:=by
  induction n generalizing lo with
  | zero=>rfl
  | succ n ih=>simp only[SumLib.Zrange_aux,List.length_cons,ih]

theorem range_length (n:Int) (hn:0≤n):Zlength (SumLib.Zrange 0 n)=n:=by
  simp only[SumLib.Zrange,Zlength,range_aux_length,Int.sub_zero,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]

private theorem sum_map_bounds (xs:List Int) (f:Int→Int) (bound:Int)
    (h:∀x∈xs,0≤f x ∧ f x≤bound):0≤(xs.map f).sum ∧ (xs.map f).sum≤(xs.length:Int)*bound:=by
  induction xs with
  | nil=>simp only[List.map_nil,List.sum_nil,List.length_nil,Int.natCast_zero,Int.zero_mul,le_refl,and_self]
  | cons a xs ih=>
    have ha:=h a List.mem_cons_self
    have ht:=ih (fun x hx=>h x (List.mem_cons_of_mem a hx))
    simp only[List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one]
    constructor <;> nlinarith only[ha.1,ha.2,ht.1,ht.2]

theorem lowcost_prefix_sum_bound (cost:List Int) (bound i:Int) (hi:0≤i) (_hb:0≤bound)
    (h:∀v,v∈SumLib.Zrange 0 i → 0≤Znth v cost 0 ∧ Znth v cost 0≤bound):
    0≤lowcost_prefix_sum i cost ∧ lowcost_prefix_sum i cost≤i*bound:=by
  have he:(SumLib.Zrange 0 i).length=i.toNat:=by
    simp only[SumLib.Zrange,Int.sub_zero,range_aux_length]
  have hb:=sum_map_bounds (SumLib.Zrange 0 i) (fun v=>Znth v cost 0) bound h
  simpa only[he,Int.toNat_of_nonneg hi,lowcost_prefix_sum] using hb

theorem lowcost_prefix_sum_entry_safe (cost:List Int) (bound:Int)
    (hw:prim_input_weight_bound (Zlength cost) bound) (hv:lowcost_values_in_range bound cost)
    (i:Int) (hi:0≤i ∧ i<Zlength cost):
    INT64_MIN≤lowcost_prefix_sum i cost+Znth i cost 0 ∧ lowcost_prefix_sum i cost+Znth i cost 0≤INT64_MAX:=by
  have hb:=lowcost_prefix_sum_bound cost bound (i+1) (by omega) hw.1
    (fun v hv'=>hv v (by have he:=(SumLib.In_Zrange 0 (i+1) v).mpr hv';omega))
  rw[lowcost_prefix_sum_snoc i cost hi.1] at hb
  have hp:=mul_le_mul_of_nonneg_right (show i+1≤Zlength cost by omega) hw.1
  constructor
  · change (-9223372036854775808:Int)≤_
    omega
  · exact hb.2.trans (hp.trans hw.2)

theorem initSt_lowcost_sum_matches_state (n:Int) (g:G) (src inf:Int) (hs:src=0) (hn:0<n)
    (hw:prim_input_weight_bound n inf):
    lowcost_sum_matches_state (initSt g src) (replace_Znth 0 0 (repeat_Z inf n)):=by
  subst src
  have hl:Zlength (repeat_Z inf n)=n:=by
    simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  constructor
  · unfold lowcost_state_sum lowcost_vertex_sum
    rw[initSt_vertices]
    simp only[List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rw[Znth_replace_Znth_Same 0 _ 0 0 (by rw[hl];omega)]
    rfl
  · intro i hi
    apply lowcost_prefix_sum_entry_safe _ inf _ (init_lowcost_values_in_range n inf hw.1 hn) i hi
    simpa only[Zlength_replace_Znth,hl] using hw

theorem lowcost_values_replace (cost:List Int) (bound idx value:Int)
    (hi:0≤idx ∧ idx<Zlength cost) (hv:0≤value ∧ value≤bound)
    (hc:lowcost_values_in_range bound cost):lowcost_values_in_range bound (replace_Znth idx value cost):=by
  intro v hb
  rw[Zlength_replace_Znth] at hb
  by_cases he:idx=v
  · subst v
    rw[Znth_replace_Znth_Same 0 _ idx value hi]
    exact hv
  · rw[Znth_replace_Znth_Diff 0 _ idx v value hi hb he]
    exact hc v hb

theorem lowcost_sum_matches_state_replace_outside (g:G) (s:St) (cost:List Int) (idx value bound:Int)
    (hg:growing_subgraph_state g s) (hout:¬vvalid s.graph_in_state idx)
    (hi:0≤idx ∧ idx<Zlength cost) (hv:0≤value ∧ value≤bound)
    (hw:prim_input_weight_bound (Zlength cost) bound)
    (hb:∀v,v∈g.graph_vertices → 0≤v ∧ v<Zlength cost)
    (hc:lowcost_values_in_range bound cost) (hm:lowcost_sum_matches_state s cost):
    lowcost_sum_matches_state s (replace_Znth idx value cost):=by
  constructor
  · rw[←hm.1]
    unfold lowcost_state_sum lowcost_vertex_sum
    congr 1
    apply List.map_congr_left
    intro v hv'
    have hs: vvalid s.graph_in_state v:=(bijective_vertices _ hg.1 v).mp hv'
    exact Znth_replace_Znth_Diff 0 cost idx v value hi (hb v (hg.2.2.1.subgraph2_vertex v hs))
      (by intro he;subst v;exact hout hs)
  · intro i hi'
    apply lowcost_prefix_sum_entry_safe _ bound _ (lowcost_values_replace cost bound idx value hi hv hc) i hi'
    simpa only[Zlength_replace_Znth] using hw

theorem full_state_vertex_perm (n:Int) (m:List (List Int)) (g:G) (inf:Int) (s:St)
    (hm:adjacency_matrix_model n m g inf) (hg:growing_subgraph_state g s)
    (hc:state_vertex_count s=n):(bijective_listV s.graph_in_state).Perm (SumLib.Zrange 0 n):=by
  have hn:0≤n:=by rw[←hm.1.1];exact Zlength_nonneg _
  have hs:(bijective_listV s.graph_in_state)⊆SumLib.Zrange 0 n:=by
    intro v hv
    exact (hm.2.1 v).mp (hg.2.2.1.subgraph2_vertex v ((bijective_vertices _ hg.1 v).mp hv))
  apply (List.subperm_of_subset (bijective_listV_NoDup _ hg.1) hs).perm_of_length_le
  have hr:=range_length n hn
  change Zlength (bijective_listV s.graph_in_state)=n at hc
  exact Nat.le_of_eq (Int.ofNat.inj (hc.trans hr.symm)).symm

theorem lowcost_prefix_sum_full_state (n:Int) (m:List (List Int)) (g:G) (inf:Int) (s:St) (cost:List Int)
    (hm:adjacency_matrix_model n m g inf) (hg:growing_subgraph_state g s)
    (hc:state_vertex_count s=n) (hs:lowcost_sum_matches_state s cost):
    lowcost_prefix_sum n cost=graph_total_weight s.graph_in_state:=by
  have hp:=full_state_vertex_perm n m g inf s hm hg hc
  exact ((hp.map (fun v=>Znth v cost 0)).sum_eq).symm.trans hs.1


theorem candidate_vertex_cost_lt (g:G) (s:St) (cost:List Int) (parent:List E) (inf v:Int)
    (h:candidate_vertex g s cost parent inf v):Znth v cost 0<inf:=h.2.2.2.1

theorem min_vertex_in_range_skip_not_candidate (g:G) (s:St) (j inf idx:Int) (cost:List Int) (parent:List E)
    (hj:0≤j) (hno:¬candidate_vertex g s cost parent inf j)
    (hm:min_vertex_in_range g s j inf idx cost parent):min_vertex_in_range g s (j+1) inf idx cost parent:=by
  rcases hm with ⟨he,hn⟩|⟨hc,hi,hmin⟩
  · refine Or.inl ⟨he,?_⟩
    intro v hv
    have hb:=(SumLib.In_Zrange 0 (j+1) v).mpr hv
    by_cases he:v=j
    · exact he ▸ hno
    · exact hn v ((SumLib.In_Zrange 0 j v).mp (by omega))
  · refine Or.inr ⟨hc,(SumLib.In_Zrange 0 (j+1) idx).mp (by have hi':=(SumLib.In_Zrange 0 j idx).mpr hi;omega),?_⟩
    intro v hv hcv
    have hb:=(SumLib.In_Zrange 0 (j+1) v).mpr hv
    have he:v≠j:=by intro he;subst v;exact hno hcv
    exact hmin v ((SumLib.In_Zrange 0 j v).mp (by omega)) hcv

theorem min_vertex_in_range_skip_not_better_from_value (g:G) (s:St) (j inf best idx:Int)
    (cost:List Int) (parent:List E) (hj:0≤j) (hm:min_vertex_in_range g s j inf idx cost parent)
    (hb:best≤Znth j cost 0) (hneg:idx= -1 → best=inf) (hpos:idx≠ -1 → best=Znth idx cost 0):
    min_vertex_in_range g s (j+1) inf idx cost parent:=by
  rcases hm with ⟨he,hn⟩|⟨hc,hi,hmin⟩
  · apply min_vertex_in_range_skip_not_candidate g s j inf idx cost parent hj _ (Or.inl ⟨he,hn⟩)
    intro hc
    have hlt:=candidate_vertex_cost_lt g s cost parent inf j hc
    have h:=hneg he
    omega
  · have hidx:0≤idx:=(SumLib.In_Zrange 0 j idx).mpr hi |>.1
    have he:=hpos (by omega)
    refine Or.inr ⟨hc,(SumLib.In_Zrange 0 (j+1) idx).mp (by have hi':=(SumLib.In_Zrange 0 j idx).mpr hi;omega),?_⟩
    intro v hv hcv
    have hv':=(SumLib.In_Zrange 0 (j+1) v).mpr hv
    by_cases hjv:v=j
    · subst v;omega
    · exact hmin v ((SumLib.In_Zrange 0 j v).mp (by omega)) hcv

theorem min_vertex_in_range_take_current (g:G) (s:St) (j inf idx:Int) (cost:List Int) (parent:List E)
    (hj:0≤j) (hc:candidate_vertex g s cost parent inf j)
    (hm:min_vertex_in_range g s j inf idx cost parent)
    (hbetter:idx≠ -1 → Znth j cost 0≤Znth idx cost 0):
    min_vertex_in_range g s (j+1) inf j cost parent:=by
  refine Or.inr ⟨hc,(SumLib.In_Zrange 0 (j+1) j).mp (by omega),?_⟩
  intro v hv hcv
  have hv':=(SumLib.In_Zrange 0 (j+1) v).mpr hv
  by_cases he:v=j
  · subst v;exact le_refl _
  · have hr:=(SumLib.In_Zrange 0 j v).mp (by omega)
    rcases hm with ⟨_,hn⟩|⟨_,hi,hmin⟩
    · exact False.elim (hn v hr hcv)
    · have hi':=(SumLib.In_Zrange 0 j idx).mpr hi
      exact (hbetter (by omega)).trans (hmin v hr hcv)

theorem min_vertex_in_range_take_current_from_arrays (n:Int) (m:List (List Int)) (g:G) (s:St)
    (j inf best idx:Int) (cost:List Int) (parent:List E) (visited:List Int)
    (hmodel:adjacency_matrix_model n m g inf) (hvis:visited_matches_state g s visited)
    (hlow:lowcost_parent_match g s cost parent inf) (hmin:min_vertex_in_range g s j inf idx cost parent)
    (hj:0≤j ∧ j<n) (hv:Znth j visited 0=0) (hbetter:Znth j cost 0<best)
    (hneg:idx= -1 → best=inf) (hpos:idx≠ -1 → best=Znth idx cost 0):
    min_vertex_in_range g s (j+1) inf j cost parent:=by
  have hgj:=adjacency_matrix_vertex_in_graph n m g inf j hmodel hj
  have hout:¬vvalid s.graph_in_state j:=by
    intro h
    exact ((hvis j hgj).mpr h) hv
  have hbi:best≤inf:=by
    rcases hmin with ⟨he,_⟩|⟨hc,hi,_⟩
    · rw[hneg he]
    · have hb:=(SumLib.In_Zrange 0 j idx).mpr hi
      rw[hpos (by omega)]
      exact le_of_lt (candidate_vertex_cost_lt g s cost parent inf idx hc)
  have hcan:candidate_vertex g s cost parent inf j:=by
    refine ⟨hgj,hout,?_⟩
    rcases hlow.2 j hgj hout with hp|⟨_,hinf⟩
    · exact hp
    · omega
  apply min_vertex_in_range_take_current g s j inf idx cost parent hj.1 hcan hmin
  intro hi
  rw[←hpos hi]
  exact le_of_lt hbetter

theorem cut_edges_covered_by_candidates (n:Int) (m:List (List Int)) (g:G) (s:St)
    (cost:List Int) (parent:List E) (inf:Int) (hm:adjacency_matrix_model n m g inf)
    (hl:lowcost_parent_match g s cost parent inf) (e:E) (hc:is_cut_edge g s e):
    ∃v,v∈SumLib.Zrange 0 n ∧ candidate_vertex g s cost parent inf v ∧ is_cut_edge_to_vertex g s v e:=by
  rcases hc with ⟨u,v,hu,hv,hs⟩
  have hvg:v∈g.graph_vertices:=step_vvalid2 g e u v hs
  have ht:is_cut_edge_to_vertex g s v e:=by
    refine ⟨hv,?_,u,v,hu,hv,hs⟩
    rcases hs.2.2 with ⟨_,he⟩|⟨_,he⟩
    · exact Or.inr he.symm
    · exact Or.inl he.symm
  refine ⟨v,(hm.2.1 v).mp hvg,⟨hvg,hv,?_⟩,ht⟩
  rcases hl.2 v hvg hv with hp|⟨hn,_⟩
  · exact hp
  · exact False.elim (hn e ht)

theorem min_vertex_parent_is_min_cut_edge (n:Int) (m:List (List Int)) (g:G) (s:St)
    (cost:List Int) (parent:List E) (inf idx:Int) (hm:adjacency_matrix_model n m g inf)
    (hl:lowcost_parent_match g s cost parent inf) (hmin:min_vertex_in_range g s n inf idx cost parent)
    (hne:idx≠ -1):selected_parent_edge_is_min_cut_edge g s parent idx:=by
  rcases hmin with ⟨he,_⟩|⟨hc,_,hbest⟩
  · exact False.elim (hne he)
  · have hp:=hc.2.2
    refine ⟨hp.2.2.1.1.2.2,?_⟩
    intro e he
    obtain ⟨v,hv,hcv,hcut⟩:=cut_edges_covered_by_candidates n m g s cost parent inf hm hl e he
    have hsmall:=hcv.2.2.2.2.1.2 e hcut
    have hvweight:=hcv.2.2.2.2.2
    have himin:=hbest v hv hcv
    rw[hp.2.2.2]
    apply Z_op_le_trans _ (some (Znth v cost 0)) _
    · exact himin
    · rw[←hvweight]
      exact hsmall

theorem is_cut_edge_to_vertex_pair (g:G) (s:St) (parent:List E) (idx:V)
    (hc:is_cut_edge_to_vertex g s idx (Znth idx parent default_edge)):
    ∃u,selected_parent_pair g s parent idx u idx:=by
  rcases hc with ⟨hout,hend,u,v,hu,hv,hs⟩
  refine ⟨u,rfl,hu,hout,?_⟩
  have he:v=idx:=by
    rcases hs.2.2 with ⟨hue,hve⟩|⟨hue,hve⟩
    · rcases hend with he|he
      · exact False.elim (hout ((hue.trans he) ▸ hu))
      · exact hve.trans he
    · rcases hend with he|he
      · exact hve.trans he
      · exact False.elim (hout ((hue.trans he) ▸ hu))
  exact he ▸ hs

theorem min_vertex_parent_pair_exists (n:Int) (g:G) (s:St) (cost:List Int) (parent:List E) (inf idx:Int)
    (hm:min_vertex_in_range g s n inf idx cost parent) (hne:idx≠ -1):
    ∃u,selected_parent_pair g s parent idx u idx:=by
  rcases hm with ⟨he,_⟩|⟨hc,_,_⟩
  · exact False.elim (hne he)
  · exact is_cut_edge_to_vertex_pair g s parent idx hc.2.2.2.2.1.1

theorem unfinished_connected_state_has_candidate_vertex_by_count (n:Int) (m:List (List Int))
    (g:G) (s:St) (cost:List Int) (parent:List E) (inf:Int)
    (hm:adjacency_matrix_model n m g inf) (hconn:connected g) (hg:growing_subgraph_state g s)
    (hinh:∃x,vvalid s.graph_in_state x) (hcount:state_vertex_count s<n)
    (hl:lowcost_parent_match g s cost parent inf):candidate_vertex_exists_in_range n g s cost parent inf:=by
  classical
  by_contra hno
  have hclosed:∀u v,vvalid s.graph_in_state u → step g u v → vvalid s.graph_in_state v:=by
    intro u v hu hs
    by_contra hv
    rcases hs with ⟨e,he⟩
    obtain ⟨w,hw,hcan,_⟩:=cut_edges_covered_by_candidates n m g s cost parent inf hm hl e ⟨u,v,hu,hv,he⟩
    exact hno ⟨w,hw,hcan⟩
  obtain ⟨src,hsrc⟩:=hinh
  have hall:∀v,vvalid g v → vvalid s.graph_in_state v:=by
    intro v hv
    have hr:=hconn src v (hg.2.2.1.subgraph2_vertex src hsrc) hv
    change clos_refl_trans (step g) src v at hr
    induction hr using clos_refl_trans_induction_1n with
    | hrefl x=>exact hsrc
    | hstep x y z hxy hr ih=>exact ih (hclosed x y hsrc hxy) hv
  have hp:(bijective_listV s.graph_in_state).Perm (SumLib.Zrange 0 n):=by
    apply (List.perm_ext_iff_of_nodup (bijective_listV_NoDup _ hg.1) (SumLib.NoDup_Zrange 0 n)).mpr
    intro v
    constructor
    · intro hv
      exact (hm.2.1 v).mp (hg.2.2.1.subgraph2_vertex v ((bijective_vertices _ hg.1 v).mp hv))
    · intro hv
      exact (bijective_vertices _ hg.1 v).mpr (hall v ((hm.2.1 v).mpr hv))
  have hn:0≤n:=by rw[←hm.1.1];exact Zlength_nonneg _
  have he:state_vertex_count s=n:=by
    change Zlength (bijective_listV s.graph_in_state)=n
    rw[Zlength,hp.length_eq]
    exact range_length n hn
  omega


theorem graph_step_edge_connects (g:G) (e:E) (u v:V) (h:step_aux g e u v):edge_connects e u v:=by
  rcases h.2.2 with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact Or.inl ⟨hu.symm,hv.symm⟩
  · exact Or.inr ⟨hv.symm,hu.symm⟩

theorem add_edge_graph_addEdge (g:G) (u v:V) (e:E) (hg:gvalid g)
    (he:edge_connects e u v):addEdge g (add_edge_graph g u v e) u v e:=by
  constructor
  · intro x
    change x∈u::v::g.graph_vertices ↔ x∈g.graph_vertices ∨ x=u ∨ x=v
    simp only[List.mem_cons]
    tauto
  · intro a
    change a∈e::g.graph_edges ↔ a∈g.graph_edges ∨ a=e
    simp only[List.mem_cons,or_comm]
  · intro x y a
    constructor
    · rintro ⟨ha,hends,hxy⟩
      rcases List.mem_cons.mp ha with ha|ha
      · subst a
        refine Or.inr ⟨rfl,?_⟩
        rcases he with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
        · exact Or.inl ⟨hx.trans hu,hy.trans hv⟩
        · exact Or.inr ⟨hx.trans hv,hy.trans hu⟩
        · exact Or.inr ⟨hx.trans hu,hy.trans hv⟩
        · exact Or.inl ⟨hx.trans hv,hy.trans hu⟩
      · obtain ⟨p,q,hs⟩:=hg a ha
        exact Or.inl ⟨ha,hs.2.1,hxy⟩
    · intro h
      rcases h with ⟨ha,⟨hp,hq⟩,hxy⟩|⟨hae,hxy⟩
      · exact ⟨List.mem_cons_of_mem e ha,⟨List.mem_cons_of_mem u (List.mem_cons_of_mem v hp),List.mem_cons_of_mem u (List.mem_cons_of_mem v hq)⟩,hxy⟩
      · subst a
        have hpq:edge_endpoints_valid (add_edge_graph g u v e) e:=by
          rcases he with ⟨hu,hv⟩|⟨hu,hv⟩
          · change e.1∈u::v::g.graph_vertices ∧ e.2∈u::v::g.graph_vertices
            rw[hu,hv];exact ⟨List.mem_cons_self,List.mem_cons_of_mem u List.mem_cons_self⟩
          · change e.1∈u::v::g.graph_vertices ∧ e.2∈u::v::g.graph_vertices
            rw[hu,hv];exact ⟨List.mem_cons_of_mem u List.mem_cons_self,List.mem_cons_self⟩
        refine ⟨List.mem_cons_self,hpq,?_⟩
        rcases he with ⟨hu,hv⟩|⟨hu,hv⟩ <;> rcases hxy with ⟨hx,hy⟩|⟨hx,hy⟩
        · exact Or.inl ⟨hx.trans hu.symm,hy.trans hv.symm⟩
        · exact Or.inr ⟨hx.trans hv.symm,hy.trans hu.symm⟩
        · exact Or.inr ⟨hx.trans hv.symm,hy.trans hu.symm⟩
        · exact Or.inl ⟨hx.trans hu.symm,hy.trans hv.symm⟩

theorem addEdge_gvalid_concrete (g h:G) (u v:V) (e:E) (hg:gvalid g) (ha:addEdge g h u v e):gvalid h:=by
  intro a he
  rcases (ha.addEdge_evalid a).mp he with he|he
  · obtain ⟨x,y,hs⟩:=hg a he
    exact ⟨x,y,(ha.addEdge_step_aux x y a).mpr (Or.inl hs)⟩
  · subst a
    exact ⟨u,v,addEdge_new_step_uv g h u v e ha⟩

instance addEdgeGValid_instance:addEdgeGValid G V E:=⟨addEdge_gvalid_concrete⟩

theorem addEdge_connected_preserve (g h:G) (u v:V) (e:E) (hg:gvalid g)
    (hc:connected g) (hu:vvalid g u) (ha:addEdge g h u v e):connected h:=by
  have old (x y:V) (hx:vvalid g x) (hy:vvalid g y):reachable h x y:=
    sub_reachable g h (g_valid1:=hg) (addEdge_subgraph g h u v e ha) x y (hc x y hx hy)
  have into (x:V) (hx:vvalid h x):reachable h x u:=by
    rcases (ha.addEdge_vvalid x).mp hx with hx|rfl|rfl
    · exact old x u hx hu
    · exact ⟨0,rfl⟩
    · exact step_rt h _ _ ⟨e,addEdge_new_step_vu g h _ _ e ha⟩
  have outof (x:V) (hx:vvalid h x):reachable h u x:=by
    rcases (ha.addEdge_vvalid x).mp hx with hx|rfl|rfl
    · exact old u x hu hx
    · exact ⟨0,rfl⟩
    · exact step_rt h _ _ ⟨e,addEdge_new_step_uv g h _ _ e ha⟩
  exact fun x y hx hy=>reachable_trans x u y (into x hx) (outof y hy)

theorem selected_parent_add_to_mst_exists (g:G) (src:V) (s:St) (parent:List E) (idx u v:V)
    (_henv:PrimEnv g src) (hg:growing_subgraph_state g s) (hp:selected_parent_pair g s parent idx u v):
    ∃t,selected_parent_add_to_mst g s t parent idx:=by
  refine ⟨⟨add_edge_graph s.graph_in_state u v (Znth idx parent default_edge)⟩,u,v,hp,?_,rfl⟩
  exact add_edge_graph_addEdge _ u v _ hg.1 (graph_step_edge_connects g _ u v hp.2.2.2)

theorem selected_parent_add_to_mst_vvalid (g:G) (s t:St) (parent:List E) (idx x:V)
    (ha:selected_parent_add_to_mst g s t parent idx):
    vvalid t.graph_in_state x ↔ vvalid s.graph_in_state x ∨ x=idx:=by
  rcases ha with ⟨u,v,⟨hv,hu,hvout,hstep⟩,ha,_⟩
  subst v
  rw[ha.addEdge_vvalid]
  constructor
  · rintro (hx|rfl|rfl)
    · exact Or.inl hx
    · exact Or.inl hu
    · exact Or.inr rfl
  · rintro (hx|rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inr rfl)

theorem selected_parent_add_to_mst_growing (g:G) (s t:St) (parent:List E) (idx:V)
    (hg:growing_subgraph_state g s) (ha:selected_parent_add_to_mst g s t parent idx):
    growing_subgraph_state g t:=by
  rcases ha with ⟨u,v,⟨hv,hu,hout,hstep⟩,ha,heq⟩
  refine ⟨addEdge_gvalid_concrete _ _ u v _ hg.1 ha,
    addEdge_connected_preserve _ _ u v _ hg.1 hg.2.1 hu ha,?_,?_⟩
  · constructor
    · intro x hx
      rcases (ha.addEdge_vvalid x).mp hx with hx|rfl|rfl
      · exact hg.2.2.1.subgraph2_vertex x hx
      · exact step_vvalid1 g _ _ _ hstep
      · exact step_vvalid2 g _ _ _ hstep
    · intro x y a hs
      rcases (ha.addEdge_step_aux x y a).mp hs with hs|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact hg.2.2.1.subgraph2_step_aux x y a hs
      · exact hstep
      · exact step_sym g _ _ _ hstep
  · intro a
    rw[heq]
    exact hg.2.2.2 a

theorem selected_parent_add_to_mst_vertex_perm (g:G) (s t:St) (parent:List E) (idx:V)
    (hg:growing_subgraph_state g s) (ha:selected_parent_add_to_mst g s t parent idx):
    (bijective_listV t.graph_in_state).Perm (idx::bijective_listV s.graph_in_state):=by
  have ht:=selected_parent_add_to_mst_growing g s t parent idx hg ha
  rcases ha with ⟨u,v,⟨rfl,hu,hout,_⟩,ha,_⟩
  exact addEdge_vlist_permutation _ _ u v _ hu hout ha _ _
    (bijective_listV_NoDup _ hg.1) (bijective_vertices _ hg.1)
    (bijective_listV_NoDup _ ht.1) (bijective_vertices _ ht.1)

theorem selected_parent_add_to_mst_state_vertex_count (g:G) (s t:St) (parent:List E) (idx:V)
    (hg:growing_subgraph_state g s) (ha:selected_parent_add_to_mst g s t parent idx):
    state_vertex_count t=state_vertex_count s+1:=by
  have hl:=(selected_parent_add_to_mst_vertex_perm g s t parent idx hg ha).length_eq
  simp only[List.length_cons] at hl
  unfold state_vertex_count Zlength
  simp only[Int.ofNat_eq_coe]
  omega

theorem selected_parent_cut_edge (g:G) (s:St) (parent:List E) (idx u v:V)
    (hp:selected_parent_pair g s parent idx u v):is_cut_edge_to_vertex g s idx (Znth idx parent default_edge):=by
  rcases hp with ⟨rfl,hu,hout,hstep⟩
  refine ⟨hout,?_,u,v,hu,hout,hstep⟩
  rcases hstep.2.2 with ⟨_,hv⟩|⟨_,hv⟩
  · exact Or.inr hv.symm
  · exact Or.inl hv.symm

theorem selected_parent_has_parent (g:G) (s:St) (cost:List Int) (parent:List E) (inf idx u v:V)
    (hm:lowcost_parent_match g s cost parent inf) (hp:selected_parent_pair g s parent idx u v):
    vertex_has_parent_edge g s cost parent inf idx:=by
  have hc:=selected_parent_cut_edge g s parent idx u v hp
  have hv:vvalid g idx:=hp.1 ▸ step_vvalid2 g _ u v hp.2.2.2
  rcases hm.2 idx hv hc.1 with h|⟨hno,_⟩
  · exact h
  · exact False.elim (hno _ hc)

theorem selected_parent_lowcost_bounds (n:Int) (m:List (List Int)) (g:G) (s:St)
    (cost:List Int) (parent:List E) (inf idx u v:V) (hmodel:adjacency_matrix_model n m g inf)
    (hm:lowcost_parent_match g s cost parent inf) (hp:selected_parent_pair g s parent idx u v)
    (_hi:0≤idx ∧ idx<n):0≤Znth idx cost 0 ∧ Znth idx cost 0<inf:=by
  have hc:=selected_parent_has_parent g s cost parent inf idx u v hm hp
  have he:=hmodel.2.2.2.2.1 _ hc.1
  have hvalue:g.graph_weight (Znth idx parent default_edge)=Znth idx cost 0:=Option.some.inj hc.2.2.2
  refine ⟨?_,hc.2.1⟩
  rw[←hvalue,he.2.1]
  rcases hmodel.2.2.1 _ _ he.1.1 he.1.2 with h|h
  · exact False.elim (he.2.2.2 (he.2.1.trans h))
  · exact h.1

theorem selected_parent_edge_not_evalid_in_state (g:G) (s:St) (parent:List E) (idx u v:V)
    (hg:growing_subgraph_state g s) (hp:selected_parent_pair g s parent idx u v):
    ¬evalid s.graph_in_state (Znth idx parent default_edge):=by
  intro he
  obtain ⟨x,y,hs⟩:=hg.1 _ he
  have hev:=(graph_step_edge_connects g _ u v hp.2.2.2)
  apply hp.2.2.1
  rcases hev with ⟨_,hv⟩|⟨hv,_⟩
  · exact hv ▸ hs.2.1.2
  · exact hv ▸ hs.2.1.1

theorem graph_total_weight_add_edge_graph (g:G) (u v:V) (e:E) (he:¬evalid g e):
    graph_total_weight (add_edge_graph g u v e)=g.graph_weight e+graph_total_weight g:=by
  change (((e::g.graph_edges).dedup).map g.graph_weight).sum=_
  rw[List.dedup_cons_of_notMem he]
  rfl

theorem selected_parent_add_to_mst_lowcost_sum_matches_state (g:G) (s t:St) (cost:List Int)
    (parent:List E) (inf idx:V) (_henv:PrimEnv g 0) (hg:growing_subgraph_state g s)
    (hm:lowcost_parent_match g s cost parent inf) (hs:lowcost_sum_matches_state s cost)
    (ha:selected_parent_add_to_mst g s t parent idx):lowcost_sum_matches_state t cost:=by
  refine ⟨?_,hs.2⟩
  have hv:=selected_parent_add_to_mst_vertex_perm g s t parent idx hg ha
  have heq:lowcost_state_sum t cost=Znth idx cost 0+lowcost_state_sum s cost:=
    (hv.map (fun v=>Znth v cost 0)).sum_eq
  rcases ha with ⟨u,v,hp,ha,he⟩
  have hc:=selected_parent_has_parent g s cost parent inf idx u v hm hp
  have hn:=selected_parent_edge_not_evalid_in_state g s parent idx u v hg hp
  have hw:g.graph_weight (Znth idx parent default_edge)=Znth idx cost 0:=Option.some.inj hc.2.2.2
  rw[heq,hs.1,he,graph_total_weight_add_edge_graph _ u v _ hn,hg.2.2.2,hw]

theorem selected_parent_add_to_mst_visited_matches_replaced_len (n:Int) (m:List (List Int)) (g:G)
    (inf:Int) (s t:St) (parent:List E) (idx:V) (visited:List Int)
    (hm:adjacency_matrix_model n m g inf) (hl:Zlength (replace_Znth idx 1 visited)=n)
    (ha:selected_parent_add_to_mst g s t parent idx) (hv:visited_matches_state g s visited):
    visited_matches_state g t (replace_Znth idx 1 visited):=by
  have hi:0≤idx ∧ idx<n:=by
    rcases ha with ⟨u,v,⟨he,_,_,hs⟩,_,_⟩
    exact adjacency_matrix_vertex_bounds n m g inf idx hm (he ▸ step_vvalid2 g _ u v hs)
  rw[Zlength_replace_Znth] at hl
  intro x hx
  have hb:=adjacency_matrix_vertex_bounds n m g inf x hm hx
  rw[selected_parent_add_to_mst_vvalid g s t parent idx x ha]
  by_cases he:idx=x
  · subst x
    rw[Znth_replace_Znth_Same 0 _ idx 1 (by rw[hl];exact hi)]
    exact ⟨fun _=>Or.inr rfl,fun _=>by omega⟩
  · rw[Znth_replace_Znth_Diff 0 _ idx x 1 (by rw[hl];exact hi) (by rw[hl];exact hb) he,hv x hx]
    exact ⟨Or.inl,fun h=>h.elim id (fun h=>False.elim (he h.symm))⟩

theorem selected_parent_add_to_mst_parent_edges_match (g:G) (src:V) (s t:St) (parent:List E) (idx:V)
    (hg:growing_subgraph_state g s) (hs:selected_edges_match_state g src s parent)
    (ha:selected_parent_add_to_mst g s t parent idx):selected_edges_match_state g src t parent:=by
  have hv:=selected_parent_add_to_mst_vvalid g s t parent idx
  have hsrc: vvalid t.graph_in_state src:=(hv src ha).mpr (Or.inl hs.1)
  rcases ha with ⟨u,v,hp,hedge,heq⟩
  have hnew:vvalid t.graph_in_state idx:=(hv idx ⟨u,v,hp,hedge,heq⟩).mpr (Or.inr rfl)
  have hgin:vvalid g idx:=hp.1 ▸ step_vvalid2 g _ u v hp.2.2.2
  have hn:idx≠src:=by intro he;apply hp.2.2.1;rw[hp.1,he];exact hs.1
  refine ⟨hsrc,?_,?_⟩
  · intro x hx hxne hxt
    rcases (hv x ⟨u,v,hp,hedge,heq⟩).mp hxt with hxs|rfl
    · exact hs.2.1 x hx hxne hxs
    · exact hp.2.2.2.1
  · intro a
    rw[hedge.addEdge_evalid]
    constructor
    · rintro (ho|rfl)
      · rcases (hs.2.2 a).mp ho with ⟨x,hx,hxs,hxo,he⟩
        exact ⟨x,hx,hxs,(hv x ⟨u,v,hp,hedge,heq⟩).mpr (Or.inl hxo),he⟩
      · exact ⟨idx,hgin,hn,hnew,rfl⟩
    · rintro ⟨x,hx,hxs,hxt,he⟩
      rcases (hv x ⟨u,v,hp,hedge,heq⟩).mp hxt with hxo|rfl
      · exact Or.inl ((hs.2.2 a).mpr ⟨x,hx,hxs,hxo,he⟩)
      · exact Or.inr he


theorem selected_edges_replace_outside (g:G) (src:V) (s:St) (parent:List E) (idx:V) (value:E)
    (hs:selected_edges_match_state g src s parent)
    (hb:∀v,v∈g.graph_vertices → 0≤v ∧ v<Zlength parent)
    (hi:0≤idx ∧ idx<Zlength parent) (hout:¬vvalid s.graph_in_state idx):
    selected_edges_match_state g src s (replace_Znth idx value parent):=by
  have he (v:V) (hv:v∈g.graph_vertices) (hsv:vvalid s.graph_in_state v):
      Znth v (replace_Znth idx value parent) default_edge=Znth v parent default_edge:=
    Znth_replace_Znth_Diff default_edge parent idx v value hi (hb v hv) (by intro h;subst v;exact hout hsv)
  refine ⟨hs.1,?_,?_⟩
  · intro v hv hne hsv
    rw[he v hv hsv]
    exact hs.2.1 v hv hne hsv
  · intro e
    rw[hs.2.2 e]
    constructor
    · rintro ⟨v,hv,hne,hsv,heq⟩
      exact ⟨v,hv,hne,hsv,by rw[he v hv hsv];exact heq⟩
    · rintro ⟨v,hv,hne,hsv,heq⟩
      exact ⟨v,hv,hne,hsv,by rw[he v hv hsv] at heq;exact heq⟩

theorem scan_matrix_row_update_selected_edges_match_state (g:G) (m:List (List Int)) (inf:Int)
    (src:V) (s:St) (u:V) (xs:List V) (c0:List Int) (p0:List E) (c1:List Int) (p1:List E)
    (hs:selected_edges_match_state g src s p0)
    (hb:∀v,v∈g.graph_vertices → (0≤v ∧ v<Zlength c0) ∧ (0≤v ∧ v<Zlength p0))
    (hx:∀v,v∈xs → v∈g.graph_vertices)
    (hr:scan_matrix_row_update g m inf s u xs c0 p0 c1 p1):selected_edges_match_state g src s p1:=by
  induction hr with
  | nil=>exact hs
  | cons v rest ca pa cb pb cc pc hstep hrest ih=>
    apply ih
    · rcases hstep with ⟨hout,_,_,_,_,_,hparent⟩|⟨_,_,hparent⟩
      · rw[hparent]
        exact selected_edges_replace_outside g src s pa v _ hs (fun x h=>(hb x h).2)
          (hb v (hx v List.mem_cons_self)).2 hout
      · exact hparent ▸ hs
    · intro x hxx
      rcases hstep with ⟨_,_,_,_,_,hc,hp⟩|⟨_,hc,hp⟩
      · rw[hc,hp,Zlength_replace_Znth,Zlength_replace_Znth]
        exact hb x hxx
      · rw[hc,hp]
        exact hb x hxx
    · exact fun x h=>hx x (List.mem_cons_of_mem v h)

theorem scan_step_lengths (g:G) (m:List (List Int)) (inf:Int) (s:St) (u v:V)
    (c0:List Int) (p0:List E) (c1:List Int) (p1:List E)
    (h:scan_one_matrix_neighbor_update g m inf s u v c0 p0 c1 p1):
    Zlength c1=Zlength c0 ∧ Zlength p1=Zlength p0:=by
  rcases h with ⟨_,_,_,_,_,hc,hp⟩|⟨_,hc,hp⟩
  · rw[hc,hp,Zlength_replace_Znth,Zlength_replace_Znth];exact ⟨rfl,rfl⟩
  · rw[hc,hp];exact ⟨rfl,rfl⟩

theorem scan_step_other (g:G) (m:List (List Int)) (inf:Int) (s:St) (u cur v:V)
    (c0:List Int) (p0:List E) (c1:List Int) (p1:List E)
    (h:scan_one_matrix_neighbor_update g m inf s u cur c0 p0 c1 p1)
    (hcur:(0≤cur ∧ cur<Zlength c0) ∧ (0≤cur ∧ cur<Zlength p0))
    (hv:(0≤v ∧ v<Zlength c0) ∧ (0≤v ∧ v<Zlength p0)) (hne:cur≠v):
    Znth v c1 0=Znth v c0 0 ∧ Znth v p1 default_edge=Znth v p0 default_edge:=by
  rcases h with ⟨_,_,_,_,_,hc,hp⟩|⟨_,hc,hp⟩
  · rw[hc,hp]
    exact ⟨Znth_replace_Znth_Diff 0 c0 cur v _ hcur.1 hv.1 hne,
      Znth_replace_Znth_Diff default_edge p0 cur v _ hcur.2 hv.2 hne⟩
  · rw[hc,hp];exact ⟨rfl,rfl⟩

theorem scan_other (g:G) (m:List (List Int)) (inf:Int) (s:St) (u v:V)
    (xs:List V) (c0:List Int) (p0:List E) (c1:List Int) (p1:List E)
    (h:scan_matrix_row_update g m inf s u xs c0 p0 c1 p1)
    (hxs:∀x,x∈xs → (0≤x ∧ x<Zlength c0) ∧ (0≤x ∧ x<Zlength p0))
    (hv:(0≤v ∧ v<Zlength c0) ∧ (0≤v ∧ v<Zlength p0)) (hne:v∉xs):
    Znth v c1 0=Znth v c0 0 ∧ Znth v p1 default_edge=Znth v p0 default_edge:=by
  induction h with
  | nil=>exact ⟨rfl,rfl⟩
  | cons cur rest ca pa cb pb cc pc ht hr ih=>
    have hl:=scan_step_lengths g m inf s u cur ca pa cb pb ht
    have he:=scan_step_other g m inf s u cur v ca pa cb pb ht (hxs cur List.mem_cons_self) hv
      (by intro he;exact hne (he ▸ List.mem_cons_self))
    have hr':=ih (by intro x hx;rw[hl.1,hl.2];exact hxs x (List.mem_cons_of_mem cur hx))
      (by rw[hl.1,hl.2];exact hv) (fun h=>hne (List.mem_cons_of_mem cur h))
    exact ⟨hr'.1.trans he.1,hr'.2.trans he.2⟩

def row_result (m:List (List Int)) (inf:Int) (u v:V) (c0 c1:Int) (p0 p1:E):Prop:=
  (c1=matrix_entry m u v ∧ p1=undirected_edge u v ∧ matrix_entry m u v≠inf ∧ matrix_entry m u v<c0) ∨
  (c1=c0 ∧ p1=p0 ∧ (matrix_entry m u v=inf ∨ c0≤matrix_entry m u v))

theorem scan_target (g:G) (m:List (List Int)) (inf:Int) (s:St) (u v:V)
    (xs:List V) (c0:List Int) (p0:List E) (c1:List Int) (p1:List E)
    (h:scan_matrix_row_update g m inf s u xs c0 p0 c1 p1)
    (hxs:∀x,x∈xs → (0≤x ∧ x<Zlength c0) ∧ (0≤x ∧ x<Zlength p0))
    (hnd:xs.Nodup) (hv:v∈xs) (hout:¬vvalid s.graph_in_state v):
    row_result m inf u v (Znth v c0 0) (Znth v c1 0) (Znth v p0 default_edge) (Znth v p1 default_edge):=by
  induction h with
  | nil=>exact False.elim (List.not_mem_nil hv)
  | cons cur rest ca pa cb pb cc pc ht hr ih=>
    have hlen:=scan_step_lengths g m inf s u cur ca pa cb pb ht
    have hb:=hxs cur List.mem_cons_self
    rcases List.mem_cons.mp hv with he|hv
    · subst v
      have houtcome:=scan_other g m inf s u cur rest cb pb cc pc hr
        (by intro x hx;rw[hlen.1,hlen.2];exact hxs x (List.mem_cons_of_mem cur hx))
        (by rw[hlen.1,hlen.2];exact hb) (List.nodup_cons.mp hnd).1
      unfold row_result
      rw[houtcome.1,houtcome.2]
      rcases ht with ⟨_,hinf,hlt,_,_,hc,hp⟩|⟨hskip,hc,hp⟩
      · rw[hc,hp,Znth_replace_Znth_Same 0 ca cur _ hb.1,Znth_replace_Znth_Same default_edge pa cur _ hb.2]
        exact Or.inl ⟨rfl,rfl,hinf,hlt⟩
      · rw[hc,hp]
        exact Or.inr ⟨rfl,rfl,hskip.elim (fun h=>False.elim (hout h)) id⟩
    · have hne:cur≠v:=by intro he;subst v;exact (List.nodup_cons.mp hnd).1 hv
      have hother:=scan_step_other g m inf s u cur v ca pa cb pb ht hb (hxs v (List.mem_cons_of_mem cur hv)) hne
      have hh:=ih (by intro x hx;rw[hlen.1,hlen.2];exact hxs x (List.mem_cons_of_mem cur hx)) (List.nodup_cons.mp hnd).2 hv
      rw[hother.1,hother.2] at hh
      exact hh

theorem matrix_step_weight (n:Int) (m:List (List Int)) (g:G) (inf:Int) (e:E) (u v:V)
    (hm:adjacency_matrix_model n m g inf) (hs:step_aux g e u v):
    g.graph_weight e=matrix_entry m u v ∧ matrix_entry m u v≠inf:=by
  have he:=hm.2.2.2.2.1 e hs.1
  have hw:g.graph_weight e=matrix_entry m u v:=by
    rcases hs.2.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact he.2.1
    · exact he.2.2.1
  exact ⟨hw,fun h=>he.2.2.2 (hw.trans h)⟩

theorem cut_to_outside_iff (g:G) (s:St) (v:V) (e:E) (hout:¬vvalid s.graph_in_state v):
    is_cut_edge_to_vertex g s v e ↔ ∃u,vvalid s.graph_in_state u ∧ step_aux g e u v:=by
  constructor
  · rintro ⟨_,hend,u,w,hu,hw,hs⟩
    refine ⟨u,hu,?_⟩
    have he:w=v:=by
      rcases hs.2.2 with ⟨hue,hwe⟩|⟨hue,hwe⟩
      · rcases hend with he|he
        · exact False.elim (hout ((hue.trans he) ▸ hu))
        · exact hwe.trans he
      · rcases hend with he|he
        · exact hwe.trans he
        · exact False.elim (hout ((hue.trans he) ▸ hu))
    exact he ▸ hs
  · rintro ⟨u,hu,hs⟩
    refine ⟨hout,?_,u,v,hu,hout,hs⟩
    rcases hs.2.2 with ⟨_,he⟩|⟨_,he⟩
    · exact Or.inr he.symm
    · exact Or.inl he.symm

def parent_choice (g:G) (edges:E→Prop) (cost:Int) (parent:E) (inf:Int):Prop:=
  (parent∈g.graph_edges ∧ cost<inf ∧ min_object_of_subset Z_op_le edges (weight g) parent ∧ weight g parent=some cost) ∨
  ((∀e,¬edges e) ∧ cost=inf)

theorem parent_choice_congr (g:G) (P Q:E→Prop) (cost:Int) (parent:E) (inf:Int)
    (h:∀e,P e↔Q e) (hc:parent_choice g P cost parent inf):parent_choice g Q cost parent inf:=by
  rcases hc with ⟨hp,hlt,⟨hmem,hmin⟩,hw⟩|⟨hno,he⟩
  · exact Or.inl ⟨hp,hlt,⟨(h parent).mp hmem,fun e he=>hmin e ((h e).mpr he)⟩,hw⟩
  · exact Or.inr ⟨fun e he=>hno e ((h e).mpr he),he⟩

theorem row_result_choice (n:Int) (m:List (List Int)) (g:G) (inf:Int) (u v:V)
    (edges:E→Prop) (c0 c1:Int) (p0 p1:E) (hm:adjacency_matrix_model n m g inf)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n) (hc:parent_choice g edges c0 p0 inf)
    (hr:row_result m inf u v c0 c1 p0 p1):
    parent_choice g (fun e=>edges e ∨ step_aux g e u v) c1 p1 inf:=by
  have hentry:=hm.2.2.1 u v hu hv
  rcases hr with ⟨hc1,hp1,hne,hlt⟩|⟨hc1,hp1,hskip⟩
  · subst c1;subst p1
    have hs:=hm.2.2.2.2.2 u v hu hv hne
    have hltinf:matrix_entry m u v<inf:=hentry.elim (fun h=>False.elim (hne h)) And.right
    refine Or.inl ⟨hs.1,hltinf,⟨Or.inr hs.2.1,?_⟩,?_⟩
    · intro e he
      change Z_op_le (some (g.graph_weight (undirected_edge u v))) (some (g.graph_weight e))
      change g.graph_weight (undirected_edge u v)≤g.graph_weight e
      rw[hs.2.2]
      rcases he with he|he
      · rcases hc with ⟨_,_,⟨_,hmin⟩,hw⟩|⟨hno,_⟩
        · have hb:=hmin e he
          rw[hw] at hb
          exact (le_of_lt hlt).trans hb
        · exact False.elim (hno e he)
      · exact le_of_eq (matrix_step_weight n m g inf e u v hm he).1.symm
    · change some (g.graph_weight (undirected_edge u v))=some (matrix_entry m u v)
      rw[hs.2.2]
  · subst c1;subst p1
    rcases hc with ⟨hp,hlt,⟨hmem,hmin⟩,hw⟩|⟨hno,he⟩
    · refine Or.inl ⟨hp,hlt,⟨Or.inl hmem,?_⟩,hw⟩
      intro e he
      rcases he with he|he
      · exact hmin e he
      · have hm':=matrix_step_weight n m g inf e u v hm he
        rw[hw]
        change c0≤g.graph_weight e
        rw[hm'.1]
        exact hskip.elim (fun h=>False.elim (hm'.2 h)) id
    · refine Or.inr ⟨?_,he⟩
      intro e hed
      rcases hed with hed|hed
      · exact hno e hed
      · have hm':=matrix_step_weight n m g inf e u v hm hed
        have hlt:=hentry.elim (fun h=>False.elim (hm'.2 h)) And.right
        rcases hskip with hinf|hbound
        · exact hm'.2 hinf
        · omega

theorem scan_matrix_row_full_update_lowcost_parent_match_after_add (n:Int) (m:List (List Int))
    (g:G) (inf:Int) (s t:St) (c0:List Int) (p0:List E) (c1:List Int) (p1:List E) (u:V)
    (hm:adjacency_matrix_model n m g inf) (hc:lowcost_parent_match g s c0 p0 inf)
    (ha:selected_parent_add_to_mst g s t p0 u)
    (hr:scan_matrix_row_full_update n g m inf t u c0 p0 c1 p1):lowcost_parent_match g t c1 p1 inf:=by
  have hlen:=scan_matrix_row_update_lengths g m inf t u (SumLib.Zrange 0 n) c0 p0 c1 p1 hr
  have hu:0≤u ∧ u<n:=by
    rcases ha with ⟨x,y,hp,_,_⟩
    exact adjacency_matrix_vertex_bounds n m g inf u hm (hp.1 ▸ step_vvalid2 g _ x y hp.2.2.2)
  have hxs:∀v,v∈SumLib.Zrange 0 n → (0≤v ∧ v<Zlength c0) ∧ (0≤v ∧ v<Zlength p0):=
    fun v hv=>hc.1 v ((hm.2.1 v).mpr hv)
  refine ⟨?_,?_⟩
  · intro v hv
    rw[hlen.1,hlen.2]
    exact hc.1 v hv
  · intro v hv hout
    have hvo:¬vvalid s.graph_in_state v:=fun h=>hout ((selected_parent_add_to_mst_vvalid g s t p0 u v ha).mpr (Or.inl h))
    have hres:=scan_target g m inf t u v (SumLib.Zrange 0 n) c0 p0 c1 p1 hr hxs
      (SumLib.NoDup_Zrange 0 n) ((hm.2.1 v).mp hv) hout
    have hchoice:parent_choice g (is_cut_edge_to_vertex g s v) (Znth v c0 0) (Znth v p0 default_edge) inf:=hc.2 v hv hvo
    have hresult:=row_result_choice n m g inf u v _ _ _ _ _ hm hu
      (adjacency_matrix_vertex_bounds n m g inf v hm hv) hchoice hres
    apply parent_choice_congr g _ (is_cut_edge_to_vertex g t v) _ _ inf _ hresult
    intro e
    rw[cut_to_outside_iff g t v e hout,cut_to_outside_iff g s v e hvo]
    constructor
    · rintro (⟨x,hx,he⟩|he)
      · exact ⟨x,(selected_parent_add_to_mst_vvalid g s t p0 u x ha).mpr (Or.inl hx),he⟩
      · exact ⟨u,(selected_parent_add_to_mst_vvalid g s t p0 u u ha).mpr (Or.inr rfl),he⟩
    · rintro ⟨x,hx,he⟩
      rcases (selected_parent_add_to_mst_vvalid g s t p0 u x ha).mp hx with hx|hx
      · exact Or.inl ⟨x,hx,he⟩
      · subst x;exact Or.inr he

theorem scan_matrix_row_full_update_lowcost_parent_match_init (n:Int) (m:List (List Int))
    (g:G) (inf src:Int) (c1:List Int) (p1:List E) (hm:adjacency_matrix_model n m g inf)
    (hs:src=0) (hn:2≤n)
    (hr:scan_matrix_row_full_update n g m inf (initSt g src) src
      (replace_Znth src 0 (repeat_Z inf n)) (default_edge_list n) c1 p1):
    lowcost_parent_match g (initSt g src) c1 p1 inf:=by
  subst src
  have hl:Zlength (repeat_Z inf n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hcl:Zlength (replace_Znth 0 0 (repeat_Z inf n))=n:=by rw[Zlength_replace_Znth,hl]
  have hpl:Zlength (default_edge_list n)=n:=by simp only[default_edge_list,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have hlen:=scan_matrix_row_update_lengths g m inf (initSt g 0) 0 (SumLib.Zrange 0 n) _ _ c1 p1 hr
  have hxs:∀v,v∈SumLib.Zrange 0 n →
      (0≤v ∧ v<Zlength (replace_Znth 0 0 (repeat_Z inf n))) ∧ (0≤v ∧ v<Zlength (default_edge_list n)):=by
    intro v hv
    rw[hcl,hpl]
    exact ⟨(SumLib.In_Zrange 0 n v).mpr hv,(SumLib.In_Zrange 0 n v).mpr hv⟩
  refine ⟨?_,?_⟩
  · intro v hv
    rw[hlen.1,hlen.2,hcl,hpl]
    have hb:=adjacency_matrix_vertex_bounds n m g inf v hm hv
    exact ⟨hb,hb⟩
  · intro v hv hout
    have hb:=adjacency_matrix_vertex_bounds n m g inf v hm hv
    have hne:v≠0:=by intro he;exact hout ((initSt_vvalid g 0 v).mpr he)
    have hold:Znth v (replace_Znth 0 0 (repeat_Z inf n)) 0=inf:=by
      rw[Znth_replace_Znth_Diff 0 _ 0 v 0 (by rw[hl];omega) (by rw[hl];exact hb) (Ne.symm hne)]
      exact Znth_repeat_lt 0 n.toNat v inf (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg (show 0≤n by omega)] using hb)
    have hchoice:parent_choice g (fun _=>False) _ (Znth v (default_edge_list n) default_edge) inf:=
      Or.inr ⟨fun _ h=>h,hold⟩
    have hres:=scan_target g m inf (initSt g 0) 0 v (SumLib.Zrange 0 n) _ _ c1 p1 hr hxs
      (SumLib.NoDup_Zrange 0 n) ((hm.2.1 v).mp hv) hout
    have hresult:=row_result_choice n m g inf 0 v _ _ _ _ _ hm (by change (0:Int)≤0 ∧ 0<n;omega) hb hchoice hres
    apply parent_choice_congr g _ (is_cut_edge_to_vertex g (initSt g 0) v) _ _ inf _ hresult
    intro e
    rw[cut_to_outside_iff g (initSt g 0) v e hout]
    constructor
    · rintro (h|h)
      · exact False.elim h
      · exact ⟨0,(initSt_vvalid g 0 0).mpr rfl,h⟩
    · rintro ⟨x,hx,he⟩
      have hx':=(initSt_vvalid g 0 x).mp hx
      subst x
      exact Or.inr he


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

open GraphLib.examples.prim GraphLib.LeanSupport

theorem range_iter_unfold_concrete {S A:Type} (lo hi:Int) (body:Int→A→program S A) (a:A):
    Sets.equiv (range_iter lo hi body a)
      (range_iter_f hi body (fun p=>range_iter p.1 hi body p.2) (lo,a)):=by
  have h:=Rec_unfold (range_iter_f hi body)
  exact h (by unfold range_iter_f;state_mono_cont_auto) (lo,a)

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

theorem adjacency_matrix_bijective_vertex_count (n:Int) (m:List (List Int)) (g:G) (inf:Int)
    (hg:gvalid g) (hm:adjacency_matrix_model n m g inf):Zlength (bijective_listV g)=n:=by
  have hp:(bijective_listV g).Perm (SumLib.Zrange 0 n):=by
    apply (List.perm_ext_iff_of_nodup (bijective_listV_NoDup g hg) (SumLib.NoDup_Zrange 0 n)).mpr
    intro v
    exact (bijective_vertices g hg v).trans (hm.2.1 v)
  rw[Zlength,hp.length_eq]
  exact range_length n (by rw[←hm.1.1];exact Zlength_nonneg _)

theorem selected_parent_Prim_body_rel (g:G) (s t:St) (parent:List E) (idx:V)
    (hm:selected_parent_edge_is_min_cut_edge g s parent idx)
    (ha:selected_parent_add_to_mst g s t parent idx):Prim_body g s () t:=by
  rcases ha with ⟨u,v,hp,ha,_⟩
  exact ⟨Znth idx parent default_edge,s,⟨hm,rfl⟩,(u,v),s,⟨hp.2,rfl⟩,ha⟩

theorem selected_parent_prim2_loop_step (n:Int) (m:List (List Int)) (g:G) (inf i:Int)
    (X:Unit→St→Prop) (s t:St) (parent:List E) (idx:V) (hg:gvalid g)
    (hm:adjacency_matrix_model n m g inf) (hi:1≤i) (hin:i<n)
    (hs:safeExec (prim_state_is s) (Prim2_loop g (i-1)) X)
    (hmin:selected_parent_edge_is_min_cut_edge g s parent idx)
    (ha:selected_parent_add_to_mst g s t parent idx):safeExec (prim_state_is t) (Prim2_loop g i) X:=by
  have hcount:=adjacency_matrix_bijective_vertex_count n m g inf hg hm
  rcases hs with ⟨s0,hs0,hsafe⟩
  change s0=s at hs0
  subst s0
  refine ⟨t,rfl,?_⟩
  intro r t1 htail
  apply hsafe r t1
  apply (range_iter_unfold_concrete (i-1) (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) () s r t1).mpr
  refine Or.inl ⟨(),s,⟨by omega,rfl⟩,(),t,selected_parent_Prim_body_rel g s t parent idx hmin ha,?_⟩
  simpa only[Int.sub_add_cancel] using htail

theorem Prim2_loop_finish (n:Int) (m:List (List Int)) (g:G) (inf i:Int) (X:Unit→St→Prop) (s:St)
    (hg:gvalid g) (hm:adjacency_matrix_model n m g inf) (hi:n≤i) (hin:i≤n)
    (hs:safeExec (prim_state_is s) (Prim2_loop g (i-1)) X):
    safeExec (prim_state_is s) (MonadLib.StateRelMonad.ret ()) X:=by
  have hcount:=adjacency_matrix_bijective_vertex_count n m g inf hg hm
  rcases hs with ⟨s0,hs0,hsafe⟩
  change s0=s at hs0
  subst s0
  refine ⟨s,rfl,?_⟩
  intro r t hr
  apply hsafe r t
  apply (range_iter_unfold_concrete (i-1) (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) () s r t).mpr
  exact Or.inr ⟨(),s,⟨by omega,rfl⟩,hr⟩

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
    have hadd2:=add_edge_graph_addEdge y1 u v e hlegal.1 (graph_step_edge_connects r e u v hrstep)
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
    rcases graph_step_edge_connects g e u v hstep with ⟨_,hv⟩|⟨hv,_⟩
    · exact hv ▸ hs.2.1.2
    · exact hv ▸ hs.2.1.1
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


end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib
