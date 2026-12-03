import SimpleC.SL.LeanPrinterPrelude
import GraphLib.examples.dijkstra
import ListLib.Base.Positional
import SumLib.ZRange
namespace DijkstraGraph
open AUXLib GraphLib SumLib
set_option maxHeartbeats 800000
abbrev V:=Int
abbrev E:=Int×Int
def max_vertices:Int:=10
def infinity:Int:=1000000000
structure G where
  vertex_count:Int
  edge_weight:Int→Int→Option Int
abbrev vertex_count:=G.vertex_count
abbrev edge_weight:=G.edge_weight
def vertex_valid (g:G) (v:Int):Prop:=0≤v ∧ v<g.vertex_count
def graph_step (g:G) (u v:Int):Prop:=vertex_valid g u ∧ vertex_valid g v ∧ ∃w,g.edge_weight u v=some w
def edge_valid (g:G) (e:E):Prop:=graph_step g e.1 e.2
def graph_wf (g:G):Prop:=(0≤g.vertex_count ∧ g.vertex_count≤max_vertices) ∧ ∀v,vertex_valid g v→g.edge_weight v v=none
def vertices (g:G):List Int:=Zrange 0 g.vertex_count
def matrix_shape (n:Int) (rows:List (List Int)):Prop:=Zlength rows=n ∧ ∀i,0≤i ∧ i<n→Zlength (Znth i rows [])=n
def cell_value_safe (x:Int):Prop:= -infinity≤x ∧ x≤infinity
def matrix_values_safe (n:Int) (rows:List (List Int)):Prop:=∀i j,0≤i ∧ i<n→0≤j ∧ j<n→cell_value_safe (Znth j (Znth i rows []) infinity)
def cell_as_distance (x:Int):Option Int:=if x=infinity then none else some x
def distance_as_cell : Option Int→Int | some x=>x | none=>infinity
def matrix_distance (rows:List (List Int)) (u v:Int):Option Int:=cell_as_distance (Znth v (Znth u rows []) infinity)
def matrix_graph_model (g:G) (rows:List (List Int)):Prop:=graph_wf g ∧ matrix_shape max_vertices rows ∧ matrix_values_safe max_vertices rows ∧ ∀u v,vertex_valid g u→vertex_valid g v→g.edge_weight u v=matrix_distance rows u v
instance graph_instance : Graph G V E where
  vvalid:=vertex_valid
  evalid:=edge_valid
  step_aux:=fun g e u v=>e=(u,v) ∧ graph_step g u v
instance gvalid_instance : GValid G:=⟨graph_wf⟩
instance stepvalid_instance : StepValid G V E where
  step_vvalid1:=fun _ _ _ _ h=>h.2.1
  step_vvalid2:=fun _ _ _ _ h=>h.2.2.1
  step_evalid:=by intro g e u v h;rcases h with ⟨rfl,h⟩;exact h
instance stepunique_instance : StepUniqueDirected G V E where
  step_aux_unique:=by
    intro g e u v x y hg h1 h2
    exact Prod.mk.inj (h1.1.symm.trans h2.1)
instance simple_graph_instance : SimpleGraph G V E where
  no_multiple_edge:=fun _ _ _ _ _ _ h1 h2=>h1.1.trans h2.1.symm
  no_self_loop:=by
    intro g e v hg h
    obtain ⟨w,hw⟩:=h.2.2.2
    rw [hg.2 v h.2.1] at hw
    contradiction
instance finite_instance : FiniteGraph G V E where
  listV:=vertices
  finite_vertices:=by
    intro g hg v hv
    exact (In_Zrange 0 g.vertex_count v).mp hv
instance vlist_bijective_instance : VListBijective G V E where
  bijective_listV:=vertices
  bijective_listV_NoDup:=fun _ _=>NoDup_Zrange _ _
  bijective_vertices:=fun _ _ _=>(In_Zrange _ _ _).symm
instance weight_instance : EdgeWeight G E:=⟨fun g e=>g.edge_weight e.1 e.2⟩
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
theorem step_iff (g:G) (u v:V):step g u v↔graph_step g u v:=by
  constructor
  · rintro ⟨e,h⟩;exact h.2
  · intro h;exact ⟨(u,v),rfl,h⟩
end DijkstraGraph
