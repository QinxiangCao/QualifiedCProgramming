import SimpleC.SL.LeanPrinterPrelude
import MonadLib.MonadErr.monadesafe_lib
import GraphLib.reachable.reachable_basic
import GraphLib.reachable.reachable_restricted
import GraphLib.graph_basic
import SumLib.ZRange
namespace Kosaraju
open AUXLib SumLib GraphLib MonadLib MonadLib.MonadErr
open scoped MonadLib.MonadNotation
set_option maxHeartbeats 1000000
noncomputable section

structure AdjGraph where
  adj_verts : Int
  adj_fwd : List (List Int)
  adj_rev : List (List Int)
export AdjGraph (adj_verts adj_fwd adj_rev)
def adj_vvalid (g:AdjGraph) (v:Int) : Prop := 0≤v ∧ v<g.adj_verts
def adj_evalid (g:AdjGraph) (e:Int×Int) : Prop := adj_vvalid g e.1 ∧ adj_vvalid g e.2
def adj_step_aux (g:AdjGraph) (e:Int×Int) (x y:Int) : Prop :=
  e=(x,y) ∧ adj_vvalid g x ∧ adj_vvalid g y ∧ y∈Znth x g.adj_fwd []
def AdjGraphValid (g:AdjGraph) : Prop :=
  Zlength g.adj_fwd=g.adj_verts ∧ Zlength g.adj_rev=g.adj_verts ∧
  (∀u,adj_vvalid g u → ∀v,v∈Znth u g.adj_fwd [] → adj_vvalid g v) ∧
  (∀u,adj_vvalid g u → ∀v,v∈Znth u g.adj_rev [] → adj_vvalid g v) ∧
  ∀u v,adj_vvalid g u → adj_vvalid g v → (v∈Znth u g.adj_fwd [] ↔ u∈Znth v g.adj_rev [])
instance graph_instance : Graph AdjGraph Int (Int×Int) := ⟨adj_vvalid,adj_evalid,adj_step_aux⟩
instance gvalid_instance : GValid AdjGraph := ⟨AdjGraphValid⟩
instance stepvalid_instance : StepValid AdjGraph Int (Int×Int) where
  step_vvalid1 := fun _ _ _ _ h => h.2.1
  step_vvalid2 := fun _ _ _ _ h => h.2.2.1
  step_evalid := by intro g e u v h; rcases h with ⟨rfl,hu,hv,_⟩; exact ⟨hu,hv⟩
instance stepunique_instance : StepUniqueDirected AdjGraph Int (Int×Int) where
  step_aux_unique := by
    intro g e u v x y hg h1 h2
    exact Prod.mk.inj (h1.1.symm.trans h2.1)
instance finite_instance : FiniteGraph AdjGraph Int (Int×Int) where
  listV := fun g => (List.range g.adj_verts.toNat).map Int.ofNat
  finite_vertices := by
    intro g hg v hv
    refine List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr ?_,?_⟩
    · change 0≤v ∧ v<g.adj_verts at hv; omega
    · change (v.toNat:Int)=v; exact Int.toNat_of_nonneg hv.1
instance vlist_instance : VListBijective AdjGraph Int (Int×Int) := finite_graph_vlist_bijective _ _ _

structure KSt where
  timer : Nat
  finish : Int → Nat
  visited1 : Int → Prop
  visited2 : Int → Prop
  scc_id : Int → Nat
  scc_next : Nat
export KSt (timer finish visited1 visited2 scc_id scc_next)
def init_st : KSt := ⟨0,fun _ => 0,fun _ => False,fun _ => False,fun _ => 0,0⟩
def count_pred {A:Type} (p:A → Prop) : List A → Nat
  | [] => 0
  | x::xs => @ite Nat (p x) (Classical.propDecidable _) (count_pred p xs+1) (count_pred p xs)
def cardV (g:AdjGraph) (p:Int → Prop) : Nat := count_pred p (bijective_listV g)
def FinishedCount (g:AdjGraph) (s:KSt) : Prop := s.timer=cardV g (fun v => s.finish v≠0)
def UnvisitedFinishZero (s:KSt) : Prop := ∀v,¬s.visited1 v → s.finish v=0
def TimerDominates (s:KSt) : Prop := ∀v,s.visited1 v → s.finish v≤s.timer
def TimerDominates_except (s:KSt) (u:Int) : Prop := ∀v,s.visited1 v → v≠u → s.finish v≤s.timer
def DFSFinishInvCore (g:AdjGraph) (s:KSt) : Prop :=
  FinishedCount g s ∧ UnvisitedFinishZero s ∧ s.timer≤cardV g s.visited1 ∧ TimerDominates s
def DFSFinishScoped (g:AdjGraph) (s:KSt) : Prop :=
  (∀v,¬vvalid g v → ¬s.visited1 v) ∧ ∀v,¬vvalid g v → s.finish v=0
def DFSFinishInv (g:AdjGraph) (s:KSt) : Prop := DFSFinishInvCore g s ∧ DFSFinishScoped g s
def custom {S A:Type} (r:S → A → S → Prop) : MonadErr.M S A := ⟨r,fun _ => False⟩
def visit1 (u:Int) : program KSt Unit := custom (fun a _ b =>
  (∀v,b.visited1 v ↔ a.visited1 v ∨ v=u) ∧ b.timer=a.timer ∧ b.finish=a.finish ∧
  b.visited2=a.visited2 ∧ b.scc_id=a.scc_id ∧ b.scc_next=a.scc_next)
def visit2 (u:Int) : program KSt Unit := custom (fun a _ b =>
  (∀v,b.visited2 v ↔ a.visited2 v ∨ v=u) ∧ b.timer=a.timer ∧ b.finish=a.finish ∧
  b.visited1=a.visited1 ∧ b.scc_id=a.scc_id ∧ b.scc_next=a.scc_next)
def set_finish (u:Int) (t:Nat) : program KSt Unit := custom (fun a _ b =>
  b.timer=a.timer+1 ∧ b.finish u=t+1 ∧ (∀v,v≠u → b.finish v=a.finish v) ∧
  b.visited1=a.visited1 ∧ b.visited2=a.visited2 ∧ b.scc_id=a.scc_id ∧ b.scc_next=a.scc_next)
def set_scc_id (u root:Int) : program KSt Unit := custom (fun a _ b =>
  b.scc_id u=a.scc_id root ∧ (∀v,v≠u → b.scc_id v=a.scc_id v) ∧
  b.timer=a.timer ∧ b.finish=a.finish ∧ b.visited1=a.visited1 ∧ b.visited2=a.visited2 ∧ b.scc_next=a.scc_next)
def set_scc_root_id (u:Int) : program KSt Unit := custom (fun a _ b =>
  b.scc_id u=a.scc_next ∧ b.scc_next=a.scc_next+1 ∧ (∀v,v≠u → b.scc_id v=a.scc_id v) ∧
  b.timer=a.timer ∧ b.finish=a.finish ∧ b.visited1=a.visited1 ∧ b.visited2=a.visited2)

def DFS_finish_f (g:AdjGraph) (W:Int → program KSt Unit) (u:Int) : program KSt Unit :=
  visit1 u ;;
  repeat_break (fun (edges:(Int×Int) → Prop) =>
    choice
      (e <- any (Int×Int) ;;
       v <- any Int ;;
       test (fun _ => ¬edges e) ;;
       test (fun s => ¬s.visited1 v) ;;
       test (fun _ => step_aux g e v u) ;;
       pre <- get (fun s pre => pre=s) ;;
       W v ;;
       assertS (fun s => DFSFinishInv g s ∧ s.visited1 v ∧ ∀x,pre.visited1 x → s.visited1 x) ;;
       MonadErr.ret (.by_continue (fun a => edges a ∨ a=e)))
      (test (fun s => ∀e v,step_aux g e v u → edges e ∨ s.visited1 v) ;;
       assertS (DFSFinishInv g) ;;
       assertS (fun s => s.timer=cardV g (fun v => s.finish v≠0)) ;;
       t <- get (fun s t => t=s.timer) ;;
       set_finish u t ;;
       MonadErr.ret (.by_break ()))) (fun _ => False)
def dfs_finish (g:AdjGraph) (u:Int) : program KSt Unit := MonadLib.Rec (DFS_finish_f g) u

def DFS_scc_f (g:AdjGraph) (root:Int) (W:Int → program KSt Unit) (u:Int) : program KSt Unit :=
  visit2 u ;;
  set_scc_id u root ;;
  repeat_break (fun (edges:(Int×Int) → Prop) =>
    choice
      (e <- any (Int×Int) ;;
       v <- any Int ;;
       test (fun _ => ¬edges e) ;;
       test (fun s => ¬s.visited2 v) ;;
       test (fun _ => step_aux g e u v) ;;
       W v ;;
       MonadErr.ret (.by_continue (fun a => edges a ∨ a=e)))
      (test (fun s => ∀e v,step_aux g e u v → edges e ∨ s.visited2 v) ;;
       assertS (fun s => s.scc_id u=s.scc_id root) ;;
       MonadErr.ret (.by_break ()))) (fun _ => False)
def dfs_scc (g:AdjGraph) (root u:Int) : program KSt Unit := MonadLib.Rec (DFS_scc_f g root) u

def finish_schedule_iter (g:AdjGraph) (root_at:Nat → Int) (idx:Nat) : Nat → program KSt Unit
  | 0 => MonadErr.ret ()
  | fuel+1 => if_else (fun s => s.visited1 (root_at idx))
      (finish_schedule_iter g root_at (idx+1) fuel)
      (dfs_finish g (root_at idx) ;; finish_schedule_iter g root_at (idx+1) fuel)
def dfs_finish_schedule (g:AdjGraph) (start fuel:Int) : program KSt Unit :=
  finish_schedule_iter g Int.ofNat start.toNat fuel.toNat
def dfs_finish_scheduleK (g:AdjGraph) (start fuel:Int) (_:Unit) : program KSt Unit := dfs_finish_schedule g start fuel
def phase2_c_step (g:AdjGraph) (root:Int) (k:program KSt Unit) : program KSt Unit :=
  if_else (fun s => s.visited2 root) k (visit2 root ;; set_scc_id root root ;; dfs_scc g root root ;; k)
def phase2_c_schedule (g:AdjGraph) (root_at:Nat → Int) (idx:Nat) : Nat → program KSt Unit
  | 0 => MonadErr.ret ()
  | fuel+1 => phase2_c_step g (root_at idx) (phase2_c_schedule g root_at (idx+1) fuel)
end
end Kosaraju
