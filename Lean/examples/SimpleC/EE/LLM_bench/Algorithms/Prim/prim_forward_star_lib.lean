import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
import GraphLib.examples.prim
import GraphLib.reachable.vpath
import MonadLib.StateRelMonad.safeexec_lib
import SumLib.ZRange
import Mathlib.Data.List.Dedup
namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open AUXLib GraphLib GraphLib.undirected.tree
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
abbrev V:=Int
abbrev E:=Int
abbrev DE:=Int
structure G where
  graph_from:E→V
  graph_to:E→V
  graph_weight:E→Int
  graph_vertices:List V
  graph_edges:List E
open G

def edge_src (g:G) (e:E):V:=g.graph_from e
def edge_dst (g:G) (e:E):V:=g.graph_to e
def edge_endpoints_valid (g:G) (e:E):Prop:=edge_src g e∈g.graph_vertices ∧ edge_dst g e∈g.graph_vertices
def graph_step (g:G) (e:E) (x y:V):Prop:=e∈g.graph_edges ∧ edge_endpoints_valid g e ∧
  ((x=edge_src g e ∧ y=edge_dst g e) ∨ (x=edge_dst g e ∧ y=edge_src g e))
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
def empty_graph_of (g:G) (src:V):G:=⟨g.graph_from,g.graph_to,g.graph_weight,[src],[]⟩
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
def is_cut_edge (g:G) (s:St) (e:E):Prop:=∃ u v,vvalid s.graph_in_state u ∧ ¬vvalid s.graph_in_state v ∧ step_aux g e u v
def get_min_cut_edge (g:G):program St E:=get (fun s e=>min_object_of_subset Z_op_le (is_cut_edge g s) (weight g) e)
def add_to_mst (u v:V) (e:E):program St Unit:=update (fun s t=>addEdge s.graph_in_state t.graph_in_state u v e)
def Prim_body (g:G):program St Unit:=
  MonadLib.StateRelMonad.bind (get_min_cut_edge g) (fun e=>MonadLib.StateRelMonad.bind (get (fun (s:St) (uv:V×V)=>vvalid s.graph_in_state uv.1 ∧ ¬vvalid s.graph_in_state uv.2 ∧ step_aux g e uv.1 uv.2)) (fun uv=>add_to_mst uv.1 uv.2 e))
noncomputable def Prim2 (g:G):program St Unit:=range_iter 0 (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) ()
noncomputable def Prim2_loop (g:G) (i:Int):program St Unit:=range_iter i (Zlength (bijective_listV g)-1) (fun _ _=>Prim_body g) ()

open SumLib

noncomputable def graph_edge_count (g : G) : Int :=
  Zlength (graph_edges g)

noncomputable def array_graph
    (n m : Int) (from_arr to_arr wt : List Int) (g : G) : Prop :=
  graph_vertices g = Zrange 0 n ∧
  graph_edges g = Zrange 0 m ∧
  0 ≤ n ∧
  0 ≤ m ∧
  Zlength from_arr = m ∧
  Zlength to_arr = m ∧
  Zlength wt = m ∧
  (∀ e, In e (Zrange 0 m) →
    graph_from g e = Znth e from_arr 0 ∧
    graph_to g e = Znth e to_arr 0 ∧
    graph_weight g e = Znth e wt 0)

noncomputable def directed_array_graph_prefix
    (e_bound : E)
    (g : G)
    (from_new to_new wt_new : List DE) : Prop :=
  (0 ≤ e_bound ∧ e_bound ≤ graph_edge_count g) ∧
  Zlength from_new = 2 * e_bound ∧
  Zlength to_new = 2 * e_bound ∧
  Zlength wt_new = 2 * e_bound ∧
  ∀ e,
    (0 ≤ e ∧ e < e_bound) →
    Znth (2 * e) from_new 0 = graph_from g e ∧
    Znth (2 * e) to_new 0 = graph_to g e ∧
    Znth (2 * e) wt_new 0 = graph_weight g e ∧
    Znth (2 * e + 1) from_new 0 = graph_to g e ∧
    Znth (2 * e + 1) to_new 0 = graph_from g e ∧
    Znth (2 * e + 1) wt_new 0 = graph_weight g e

noncomputable def directed_array_graph
    (g : G)
    (from_new to_new wt_new : List DE) : Prop :=
  directed_array_graph_prefix (graph_edge_count g) g from_new to_new wt_new

inductive is_link_chain (link:List DE):DE→List DE→Prop where
  | nil : is_link_chain link (-1) []
  | cons (cur:DE) (l:List DE):cur≠ -1 → is_link_chain link (Znth cur link 0) l → is_link_chain link cur (cur::l)


noncomputable def is_first_link_chain
    (link first : List DE) (v : V) (l : List DE) : Prop :=
  is_link_chain link (Znth v first 0) l

noncomputable def inserted_vertex_directed_edges (de_bound:DE) (from_new:List DE) (v:V):List DE := (Zrange 0 de_bound).filter (fun de=>decide (Znth de from_new 0=v))

noncomputable def vertex_directed_edges
    (g : G) (from_new : List DE) (v : V) : List DE :=
  inserted_vertex_directed_edges (2 * graph_edge_count g) from_new v

noncomputable def first_link_matches_inserted_vertex_directed_edges
    (g : G) (de_bound : DE) (from_new : List DE) (first link : List DE) : Prop :=
  Zlength first = Zlength (graph_vertices g) ∧
  Zlength link = 2 * graph_edge_count g ∧
  (0 ≤ de_bound ∧ de_bound ≤ Zlength link) ∧
  ∀ v,
    In v (graph_vertices g) →
    ∃ cl : List DE,
      is_first_link_chain link first v cl ∧
      List.Perm cl (inserted_vertex_directed_edges de_bound from_new v)

noncomputable def first_link_matches_vertex_directed_edges
    (g : G) (from_new : List DE) (first link : List DE) : Prop :=
  ∀ v,
    In v (graph_vertices g) →
    ∃ cl : List DE,
      is_first_link_chain link first v cl ∧
      List.Perm cl (vertex_directed_edges g from_new v)

noncomputable def growing_subgraph_state (g: G) (s:St) : Prop :=
  gvalid s.graph_in_state ∧
  connected s.graph_in_state ∧
  subgraph2 s.graph_in_state g

noncomputable def visited_matches_state (g: G)(s: St) (visited : List Int) : Prop :=
  ∀ v,
    In v (graph_vertices g) →
    (Znth v visited 0 ≠ 0 ↔ vvalid s.graph_in_state v)

noncomputable def parent_edges_range_state
    (g : G) (src : V) (s : St) (edge_parent : List DE) : Prop :=
  ∀ v,
    In v (graph_vertices g) →
    v ≠ src →
    vvalid s.graph_in_state v →
    (0 ≤ Znth v edge_parent 0 ∧ Znth v edge_parent 0 < 2 * graph_edge_count g)

noncomputable def parent_edges_exact_state
    (g : G) (src : V) (s : St) (edge_parent : List DE) : Prop :=
  ∀ e,
    evalid s.graph_in_state e ↔
    ∃ v,
      In v (graph_vertices g) ∧
      v ≠ src ∧
      vvalid s.graph_in_state v ∧
      e = Znth v edge_parent 0 / 2

noncomputable def parent_edges_match_state
    (g : G) (src : V) (s : St) (edge_parent : List DE) : Prop :=
  vvalid s.graph_in_state src ∧
  parent_edges_range_state g src s edge_parent ∧
  parent_edges_exact_state g src s edge_parent

noncomputable def is_cut_edge_to_vertex (g : G) (s : St) (v : V) (e : E) : Prop :=
  ¬ vvalid s.graph_in_state v ∧
  (edge_src g e = v ∨ edge_dst g e = v) ∧
  is_cut_edge g s e

noncomputable def is_min_cut_edge_to_vertex (g : G) (s : St) (v : V) (e : E) : Prop :=
  min_object_of_subset Z_op_le
    (fun e => is_cut_edge_to_vertex g s v e)
    (weight g)
    e

noncomputable def vertex_has_parent_edge
    (g : G) (s : St) (lowcost:List Int) ( edge_parent : List DE) (inf : Int) (v : V) : Prop :=
  let de := Znth v edge_parent 0;
  de ≠ -1 ∧
  (0 ≤ de ∧ de < 2 * graph_edge_count g) ∧
  Znth v lowcost 0 < inf ∧
  is_min_cut_edge_to_vertex g s v (de / 2) ∧
  weight g (de / 2) = some (Znth v lowcost 0)

noncomputable def candidate_vertex
    (g : G) (s : St) (lowcost:List Int) (edge_parent : List DE) (inf : Int) (v : V) : Prop :=
  In v (graph_vertices g) ∧
  ¬ vvalid s.graph_in_state v ∧
  vertex_has_parent_edge g s lowcost edge_parent inf v

noncomputable def candidate_vertex_exists_in_range
    (n : Int) (g : G) (s : St)
    (lowcost:List Int) (edge_parent : List DE) (inf : Int) : Prop :=
  ∃ v,
    In v (Zrange 0 n) ∧
    candidate_vertex g s lowcost edge_parent inf v

noncomputable def min_vertex_in_range
    (g : G) (s : St)
    (j inf :Int) (minIndex :V) (lowcost:List Int) (edge_parent : List DE) : Prop :=
  (minIndex = -1 ∧
   ∀ v,
     In v (Zrange 0 j) →
     ¬ candidate_vertex g s lowcost edge_parent inf v) ∨
  (candidate_vertex g s lowcost edge_parent inf minIndex ∧
   In minIndex (Zrange 0 j) ∧
   min_object_of_subset Z_op_le
       (fun v =>
          In v (Zrange 0 j) ∧
           candidate_vertex g s lowcost edge_parent inf v)
         (fun v => some (Znth v lowcost 0))
         minIndex)

noncomputable def selected_parent_edge_is_min_cut_edge
    (g : G) (s : St) (edge_parent : List DE) (minIndex : V) : Prop :=
  min_object_of_subset Z_op_le
    (fun e => is_cut_edge g s e)
    (weight g)
    (Znth minIndex edge_parent 0 / 2)

noncomputable def selected_parent_pair
    (g : G) (s : St)
    (from_new to_new edge_parent : List DE)
    (minIndex u v : V) : Prop :=
  let e := Znth minIndex edge_parent 0 / 2;
  v = minIndex ∧
  vvalid s.graph_in_state u ∧
  ¬ vvalid s.graph_in_state v ∧
  step_aux g e u v

noncomputable def selected_parent_add_to_mst
    (g : G) (s s_next : St)
    (from_new to_new edge_parent : List DE)
    (minIndex : V) : Prop :=
  ∃ u v,
    selected_parent_pair g s from_new to_new edge_parent minIndex u v ∧
    addEdge s.graph_in_state s_next.graph_in_state
      u v (Znth minIndex edge_parent 0 / 2)

noncomputable def scan_one_directed_edge_update
    (g : G) (s_next : St)
    (to_new : List DE) (wt_new : List Int)
    (lowcost_in:List Int) (edge_parent_in : List DE)
    (de : DE)
    (lowcost_out:List Int) (edge_parent_out : List DE) : Prop :=
  let v := Znth de to_new 0;
  let w := Znth de wt_new 0;
  (is_cut_edge_to_vertex g s_next v (de / 2) ∧
   w < Znth v lowcost_in 0 ∧
   lowcost_out = replace_Znth v w lowcost_in ∧
   edge_parent_out = replace_Znth v de edge_parent_in) ∨
  ((¬ is_cut_edge_to_vertex g s_next v (de / 2) ∨
    Znth v lowcost_in 0 ≤ w) ∧
   lowcost_out = lowcost_in ∧
   edge_parent_out = edge_parent_in)

inductive scan_directed_edges_update (g:G) (s_next:St) (to_new:List DE) (wt_new:List Int):List DE→List Int→List DE→List Int→List DE→Prop where
  | nil (lowcost:List Int) (edge_parent:List DE):scan_directed_edges_update g s_next to_new wt_new [] lowcost edge_parent lowcost edge_parent
  | cons (de:DE) (rest:List DE) (lc0 ep0 lc1 ep1 lc2 ep2:List Int):
      scan_one_directed_edge_update g s_next to_new wt_new lc0 ep0 de lc1 ep1 →
      scan_directed_edges_update g s_next to_new wt_new rest lc1 ep1 lc2 ep2 →
      scan_directed_edges_update g s_next to_new wt_new (de::rest) lc0 ep0 lc2 ep2


noncomputable def scan_minIndex_adjacency_update
    (g : G) (s_next : St)
    (from_new first link to_new : List DE) (wt_new : List Int)
    (minIndex : V)
    (lowcost_before : List Int) (edge_parent_before : List DE)
    (lowcost_after : List Int) (edge_parent_after : List DE) : Prop :=
  ∃ scanned_edges : List DE,
    is_first_link_chain link first minIndex scanned_edges ∧
    List.Perm scanned_edges (vertex_directed_edges g from_new minIndex) ∧
    scan_directed_edges_update
      g s_next to_new wt_new scanned_edges
      lowcost_before edge_parent_before
      lowcost_after edge_parent_after

noncomputable def scan_minIndex_adjacency_prefix_update
    (g : G) (s_next : St)
    (from_new first link to_new : List DE) (wt_new : List Int)
    (minIndex : V) (current_e : DE)
    (lowcost_before : List Int) (edge_parent_before : List DE)
    (lowcost_current : List Int) (edge_parent_current : List DE) : Prop :=
  ∃ scanned_edges remaining_edges : List DE,
    is_first_link_chain link first minIndex (scanned_edges ++ remaining_edges) ∧
    is_link_chain link current_e remaining_edges ∧
    List.Perm (scanned_edges ++ remaining_edges)
      (vertex_directed_edges g from_new minIndex) ∧
    scan_directed_edges_update
      g s_next to_new wt_new scanned_edges
      lowcost_before edge_parent_before
      lowcost_current edge_parent_current

noncomputable def lowcost_parent_match
    (g : G) (s : St)
    (lowcost:List Int) (edge_parent : List DE)
    (inf : Int) : Prop :=
  (∀ v,
    In v (graph_vertices g) →
    (0 ≤ v ∧ v < Zlength lowcost) ∧ (0 ≤ v ∧ v < Zlength edge_parent)) ∧
  ∀ v,
      In v (graph_vertices g) →
      ¬ vvalid s.graph_in_state v →
      ((∃ de,
            Znth v edge_parent 0 = de ∧
          de ≠ -1 ∧
          (0 ≤ de ∧ de < 2 * graph_edge_count g) ∧
              Znth v lowcost 0 < inf ∧
          is_min_cut_edge_to_vertex g s v (de / 2) ∧
            weight g (de / 2) = some (Znth v lowcost 0)) ∨
         ((∀ e, ¬ is_cut_edge_to_vertex g s v e) ∧
            Znth v edge_parent 0 = -1 ∧
            Znth v lowcost 0 = inf))

noncomputable def lowcost_parent_match_by
    (g : G)
    (eligible_vertex : V → Prop)
    (edge_for_vertex : V → E → Prop)
    (lowcost:List Int) (edge_parent : List DE)
    (inf : Int) : Prop :=
  (∀ v,
    In v (graph_vertices g) →
    (0 ≤ v ∧ v < Zlength lowcost) ∧ (0 ≤ v ∧ v < Zlength edge_parent)) ∧
  ∀ v,
    In v (graph_vertices g) →
    eligible_vertex v →
    ((∃ de,
        Znth v edge_parent 0 = de ∧
        de ≠ -1 ∧
        (0 ≤ de ∧ de < 2 * graph_edge_count g) ∧
        Znth v lowcost 0 < inf ∧
        min_object_of_subset Z_op_le
          (edge_for_vertex v)
          (weight g)
          (de / 2) ∧
        weight g (de / 2) = some (Znth v lowcost 0)) ∨
     ((∀ e, ¬ edge_for_vertex v e) ∧
      Znth v edge_parent 0 = -1 ∧
      Znth v lowcost 0 = inf))

noncomputable def selected_state_after_add
    (g : G) (src : V) (i n : Int)
    (s_before s_after : St)
    (from_new to_new edge_parent lowcost visited : List Int)
    (minIndex : V) : Prop :=
  (i = 0 ∧
   minIndex = src ∧
   initStPred g src s_after ∧
   lowcost = replace_Znth src 0 (List.replicate n.toNat 1000000000) ∧
   edge_parent = List.replicate n.toNat (-1) ∧
   visited = List.replicate n.toNat 0 ∧
   visited_matches_state g s_after (replace_Znth minIndex 1 visited)) ∨
  ((1 ≤ i ∧ i < n) ∧
   growing_subgraph_state g s_before ∧
   visited_matches_state g s_before visited ∧
   lowcost_parent_match g s_before lowcost edge_parent 1000000000 ∧
   selected_parent_edge_is_min_cut_edge g s_before edge_parent minIndex ∧
   ∃ u v,
     selected_parent_pair g s_before from_new to_new edge_parent minIndex u v ∧
     selected_parent_add_to_mst
       g s_before s_after from_new to_new edge_parent minIndex ∧
     visited_matches_state g s_after (replace_Znth minIndex 1 visited))

noncomputable def prim_result_graph_matches_array
    (n: Int) (rf rt rw: List Int) (g rg : G) : Prop :=
  0 ≤ n ∧
  (∀ v, In v (Zrange 0 n) → vvalid rg v) ∧
  Zlength rf = n - 1 ∧
  Zlength rt = n - 1 ∧
  Zlength rw = n - 1 ∧
  (∀ i, In i (Zrange 0 (n - 1)) →
    ∃ e,
      evalid rg e ∧
      step_aux rg e (Znth i rf 0) (Znth i rt 0) ∧
      weight g e = some (Znth i rw 0)) ∧
  (∀ e,
    evalid rg e →
    ∃ i,
      In i (Zrange 0 (n - 1)) ∧
      step_aux rg e (Znth i rf 0) (Znth i rt 0) ∧
      weight g e = some (Znth i rw 0))

noncomputable def prim_result_graph_matches_array_prefix
    (n idx : Int) (rf rt rw : List Int) (g rg : G)
    (edge_parent from_new to_new wt_new : List Int) : Prop :=
  (0 ≤ idx ∧ idx ≤ n-1) ∧
  Zlength rf = idx ∧
  Zlength rt = idx ∧
  Zlength rw = idx ∧
  (∀ k,
    In k (Zrange 0 idx) →
    let de := Znth (k + 1) edge_parent 0;
    let e := de / 2;
    evalid rg e ∧
    step_aux rg e (Znth k rf 0) (Znth k rt 0) ∧
    weight g e = some (Znth k rw 0) ∧
    Znth k rf 0 = Znth de from_new 0 ∧
    Znth k rt 0 = Znth de to_new 0 ∧
    Znth k rw 0 = Znth de wt_new 0)

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
