import SimpleC.SL.CNotation
import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_matrix_2Darray_lib
import SimpleC.EE.QCP_demos_LLM.sll_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib
open AUXLib MonadLib.StateRelMonad
open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩

variable [CEnv]
abbrev G := ZSimpleGraph.G
abbrev applyf := @DFS_adjacency_matrix_2Darray_lib.applyf
namespace DFSAdjacencyList
open ZSimpleGraph
abbrev dfs_program := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_program
abbrev dfs_step := graph_step
abbrev is_reachable := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.graph_reachable
abbrev dfs_loop := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_loop
abbrev dfs_continue := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.dfs_continue
abbrev visited_extension := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited_extension
abbrev empty_visited := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.empty_visited
noncomputable abbrev visited := DFS_adjacency_matrix_2Darray_lib.DFSAdjacencyMatrix2Darray.visited
noncomputable def addressed_sllseg (x stop:Int) (addrs values:List Int) : Assertion :=
  match addrs,values with
  | [],[] => “x=stop” && emp
  | node::addrs',datum::values' => “x=node ∧ node≠NULL” && EX next:Int,
      (&(node # struct "list" ->ₛ "data") # Int |-> datum) **
      (&(node # struct "list" ->ₛ "next") # Ptr |-> next) ** addressed_sllseg next stop addrs' values'
  | _,_ => “False”
termination_by addrs.length
noncomputable abbrev addressed_sll (x:Int) (addrs values:List Int) := addressed_sllseg x NULL addrs values
noncomputable def row_block (e:Int×(List Int×List Int)) : Assertion := addressed_sll e.1 e.2.1 e.2.2
noncomputable def list_blocks (ptrs:List Int) (addrs rows:List (List Int)) : Assertion :=
  iter_sepcon naive_C_Rules ((combine ptrs (combine addrs rows)).map row_block)
noncomputable def list_blocks_missing (u:Int) (ptrs:List Int) (addrs rows:List (List Int)) : Assertion :=
  iter_sepcon naive_C_Rules ((ListLib.remove_Znth u (combine ptrs (combine addrs rows))).map row_block)
def all_visited (vertices:List Int) (s:Int→Prop) : Prop := ∀v,v∈vertices→s v
noncomputable def linked_lists_rep (ptr n:Int) (ptrs:List Int) (addrs rows:List (List Int)) : Assertion :=
  “Zlength ptrs=n ∧ Zlength addrs=n ∧ Zlength rows=n” &&
  naive_C_Rules.PtrArray.full ptr n ptrs ** list_blocks ptrs addrs rows
noncomputable def linked_lists (ptr n:Int) (rows:List (List Int)) : Assertion :=
  EX ptrs:List Int, EX addrs:List (List Int), linked_lists_rep ptr n ptrs addrs rows
def adjacency_lists_model (g:G) (rows:List (List Int)) : Prop :=
  graph_wf g ∧ Zlength rows=vertex_count g ∧ Forall List.Nodup rows ∧
  ∀u v,vertex_valid g u→(v∈Znth u rows []↔graph_step g u v)
noncomputable def store_graph (ptr:Int) (g:G) (ptrs:List Int) (addrs rows:List (List Int)) : Assertion :=
  “adjacency_lists_model g rows” && linked_lists_rep ptr (vertex_count g) ptrs addrs rows
noncomputable def graph_except (ptr:Int) (g:G) (ptrs:List Int) (addrs rows:List (List Int)) (u:Int) : Assertion :=
  “adjacency_lists_model g rows ∧ Zlength ptrs=vertex_count g ∧ Zlength addrs=vertex_count g ∧
    Zlength rows=vertex_count g ∧ vertex_valid g u” &&
  naive_C_Rules.PtrArray.missing_i ptr u 0 (vertex_count g) ptrs ** list_blocks_missing u ptrs addrs rows
noncomputable def graph_with_rows (ptr:Int) (g:G) (rows:List (List Int)) : Assertion :=
  EX ptrs:List Int, EX addrs:List (List Int), store_graph ptr g ptrs addrs rows
noncomputable def graph (ptr:Int) (g:G) : Assertion := EX rows:List (List Int),graph_with_rows ptr g rows
end DFSAdjacencyList
open DFSAdjacencyList ZSimpleGraph

theorem seg_append (x y z:Int) (addrs1 bs vs ws:List Int) :
    addressed_sllseg x y addrs1 vs ** addressed_sllseg y z bs ws |-- addressed_sllseg x z (addrs1++bs) (vs++ws) := by
  induction addrs1 generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp only[addressed_sllseg,List.nil_append];pureIntros;rename_i he;rw[he];cancel
    | cons v vs => simp only[addressed_sllseg,List.nil_append];entailer!
  | cons node addrs1 ih =>
    cases vs with
    | nil => simp only[addressed_sllseg];entailer!
    | cons datum vs =>
      simp only[addressed_sllseg,List.cons_append]
      Intros next
      Exists next
      sep_apply (ih next vs)
      entailer!

theorem seg_sll (x y:Int) (addrs1 bs vs ws:List Int) :
    addressed_sllseg x y addrs1 vs ** addressed_sll y bs ws |-- addressed_sll x (addrs1++bs) (vs++ws) :=
  seg_append x y NULL addrs1 bs vs ws

theorem seg_length (x y:Int) (addrs1 vs:List Int) :
    addressed_sllseg x y addrs1 vs |-- “Zlength addrs1=Zlength vs” := by
  induction addrs1 generalizing x vs with
  | nil =>
    cases vs with
    | nil => intro heap h;exact rfl
    | cons v vs => intro heap h;simp only[addressed_sllseg] at h;exact False.elim h
  | cons node addrs1 ih =>
    cases vs with
    | nil => intro heap h;simp only[addressed_sllseg] at h;exact False.elim h
    | cons datum vs =>
      simp only[addressed_sllseg]
      Intros next
      prop_apply (ih next vs)
      entailer!
      simp only[Zlength_cons]
      omega

theorem reverse_split (x node:Int) (addrs1 bs vs ws:List Int) (datum:Int) (hlen:Zlength addrs1=Zlength vs) :
    addressed_sll x (addrs1++node::bs) (vs++datum::ws) |-- EX next:Int,
      addressed_sllseg x node addrs1 vs ** (&(node # struct "list" ->ₛ "data") # Int |-> datum) **
      (&(node # struct "list" ->ₛ "next") # Ptr |-> next) ** addressed_sll next bs ws := by
  induction addrs1 generalizing x vs with
  | nil =>
    cases vs with
    | nil => simp only[addressed_sll,addressed_sllseg,List.nil_append];Intros next;Exists next;entailer!
    | cons a vs => simp only[Zlength_nil,Zlength_cons] at hlen;have := Zlength_nonneg vs;omega
  | cons a addrs1 ih =>
    cases vs with
    | nil => simp only[Zlength_nil,Zlength_cons] at hlen;have := Zlength_nonneg addrs1;omega
    | cons v vs =>
      have ht:Zlength addrs1=Zlength vs := by simp only[Zlength_cons] at hlen;omega
      simp only[addressed_sll,addressed_sllseg,List.cons_append]
      Intros next
      sep_apply (ih next vs ht)
      Intros last
      Exists last next
      entailer!

theorem rows_length (ptrs:List Int) (addrs rows:List (List Int)) (n:Int)
    (hp:Zlength ptrs=n) (ha:Zlength addrs=n) (hr:Zlength rows=n) :
    Zlength (combine ptrs (combine addrs rows))=n := by
  change ListLib.Zlength (combine ptrs (combine addrs rows))=n
  rw[ListLib.Zlength_combine,ListLib.Zlength_combine]
  change min (Zlength ptrs) (min (Zlength addrs) (Zlength rows))=n
  rw[hp,ha,hr,min_self,min_self]

theorem row_read (ptrs:List Int) (addrs rows:List (List Int)) (n u:Int)
    (hp:Zlength ptrs=n) (ha:Zlength addrs=n) (hr:Zlength rows=n) (hu:0≤u ∧ u<n) :
    Znth u (combine ptrs (combine addrs rows)) (0,([],[]))=
      (Znth u ptrs 0,(Znth u addrs [],Znth u rows [])) := by
  have hb:Zlength (combine addrs rows)=n := by
    change ListLib.Zlength (combine addrs rows)=n
    rw[ListLib.Zlength_combine];change min (Zlength addrs) (Zlength rows)=n;rw[ha,hr];exact min_self n
  rw[SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.Znth_combine u ptrs (combine addrs rows) 0 ([],[]) (by rw[hp];exact hu) (by omega)]
  rw[SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.Znth_combine u addrs rows [] [] (by rw[ha];exact hu) (by omega)]


theorem store_split (ptr:Int) (g:G) (ptrs:List Int) (addrs rows:List (List Int)) (u:Int)
    (hu:vertex_valid g u) : store_graph ptr g ptrs addrs rows |--
    ((ptr+u*sizeof(PTR)) # Ptr |-> Znth u ptrs 0) ** graph_except ptr g ptrs addrs rows u **
    addressed_sll (Znth u ptrs 0) (Znth u addrs []) (Znth u rows []) := by
  rw [sizeof_ptr]
  unfold store_graph linked_lists_rep
  pureIntros
  have hp:Zlength ptrs=vertex_count g := by tauto
  have ha:Zlength addrs=vertex_count g := by tauto
  have hr:Zlength rows=vertex_count g := by tauto
  have hl:=rows_length ptrs addrs rows (vertex_count g) hp ha hr
  have hi:0≤u ∧ u<Zlength (combine ptrs (combine addrs rows)) := by rw[hl];exact hu
  sep_apply (naive_C_Rules.PtrArray.full_split_to_missing_i ptr u (vertex_count g) ptrs 0 hu)
  unfold list_blocks
  have hs:=SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.iter_sepcon_split_remove_Znth naive_C_Rules row_block u (combine ptrs (combine addrs rows)) (0,([],[])) hi
  rw[row_read ptrs addrs rows (vertex_count g) u hp ha hr hu] at hs
  sep_apply hs
  unfold graph_except list_blocks_missing row_block
  entailer!

theorem store_merge (ptr:Int) (g:G) (ptrs:List Int) (addrs rows:List (List Int)) (u:Int)
    (hu:vertex_valid g u) :
    ((ptr+u*sizeof(PTR)) # Ptr |-> Znth u ptrs 0) ** graph_except ptr g ptrs addrs rows u **
    addressed_sll (Znth u ptrs 0) (Znth u addrs []) (Znth u rows []) |-- store_graph ptr g ptrs addrs rows := by
  rw [sizeof_ptr]
  unfold graph_except list_blocks_missing
  pureIntros
  have hp:Zlength ptrs=vertex_count g := by tauto
  have ha:Zlength addrs=vertex_count g := by tauto
  have hr:Zlength rows=vertex_count g := by tauto
  have hl:=rows_length ptrs addrs rows (vertex_count g) hp ha hr
  have hi:0≤u ∧ u<Zlength (combine ptrs (combine addrs rows)) := by rw[hl];exact hu
  have hs:=SimpleC.SL.PtrArray2LibCore.PtrArray2LibCoreSig.PtrArray2Lib.iter_sepcon_merge_remove_Znth naive_C_Rules row_block u (combine ptrs (combine addrs rows)) (Znth u (combine ptrs (combine addrs rows)) (0,([],[]))) hi
  rw[replace_Znth_Znth] at hs
  rw[row_read ptrs addrs rows (vertex_count g) u hp ha hr hu] at hs
  change (addressed_sll (Znth u ptrs 0) (Znth u addrs []) (Znth u rows []) **
    iter_sepcon naive_C_Rules ((ListLib.remove_Znth u (combine ptrs (combine addrs rows))).map row_block) |--
    iter_sepcon naive_C_Rules ((combine ptrs (combine addrs rows)).map row_block)) at hs
  sep_apply hs
  have hpmerge:=naive_C_Rules.PtrArray.missing_i_merge_to_full ptr u (vertex_count g) (Znth u ptrs 0) ptrs hu
  rw[replace_Znth_Znth] at hpmerge
  sep_apply hpmerge
  unfold store_graph linked_lists_rep list_blocks
  entailer!

export DFS_adjacency_matrix_2Darray_lib (visited_bit safe_eq safe_enter safe_call safe_exit safe_result_reachable)

theorem graph_except_model (ptr:Int) (g:G) (ptrs:List Int) (addrs rows:List (List Int)) (u:Int) :
    graph_except ptr g ptrs addrs rows u |-- “adjacency_lists_model g rows” := by
  intro heap h;exact h.1.1

theorem node_seg (node next datum:Int) (hn:node≠NULL) :
    (&(node # struct "list" ->ₛ "data") # Int |-> datum) ** (&(node # struct "list" ->ₛ "next") # Ptr |-> next) |--
    addressed_sllseg node next [node] [datum] := by
  simp only[addressed_sllseg]
  Exists next
  entailer!

theorem node_sll (node next datum:Int) (addrs values:List Int) (hn:node≠NULL) :
    (&(node # struct "list" ->ₛ "data") # Int |-> datum) ** (&(node # struct "list" ->ₛ "next") # Ptr |-> next) **
    addressed_sll next addrs values |-- addressed_sll node (node::addrs) (datum::values) := by
  change _ |-- addressed_sllseg node NULL (node::addrs) (datum::values)
  rw[addressed_sllseg]
  Exists next
  entailer!

theorem null_empty (addrs values:List Int) : addressed_sll NULL addrs values |-- “addrs=[] ∧ values=[]” := by
  cases addrs with
  | nil =>
    cases values with
    | nil => intro heap h;exact ⟨rfl,rfl⟩
    | cons v vs => simp only[addressed_sll,addressed_sllseg];intro heap h;exact h.elim
  | cons node ns =>
    cases values with
    | nil => simp only[addressed_sll,addressed_sllseg];intro heap h;exact h.elim
    | cons v vs =>
      simp only[addressed_sll,addressed_sllseg]
      intro heap h
      exact (h.1.2 h.1.1.symm).elim


theorem visited_snoc (done:List Int) (v:Int) (s t:Int→Prop)
    (hd:all_visited done s) (he:visited_extension s t) (hv:t v) : all_visited (done++[v]) t := by
  intro w hw
  rcases List.mem_append.mp hw with hw|hw
  · exact he w (hd w hw)
  · have hh:w=v := List.mem_singleton.mp hw;subst w;exact hv

theorem row_neighbor (g:G) (rows:List (List Int)) (u v:Int) (pre suffix:List Int)
    (hm:adjacency_lists_model g rows) (hu:vertex_valid g u) (hr:Znth u rows []=pre++v::suffix) :
    graph_step g u v := by
  apply (hm.2.2.2 u v hu).mp
  rw[hr]
  exact List.mem_append.mpr (Or.inr (List.mem_cons_self))

theorem row_complete (g:G) (rows:List (List Int)) (u:Int) (s:Int→Prop)
    (hm:adjacency_lists_model g rows) (hu:vertex_valid g u) (hv:all_visited (Znth u rows []) s) :
    ∀v,graph_step g u v→s v := by
  intro v he;exact hv v ((hm.2.2.2 u v hu).mpr he)
end SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib
