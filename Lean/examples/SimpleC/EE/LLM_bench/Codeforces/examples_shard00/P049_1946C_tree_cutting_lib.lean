import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Relations
import MaxMinLib.MaxMin
import SumLib.ZRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
abbrev Edge := Int × Int

def EdgePresent (edges : List Edge) (removed : Edge → Prop) (u v : Int) : Prop :=
  ((u,v) ∈ edges ∨ (v,u) ∈ edges) ∧ ¬removed (u,v) ∧ ¬removed (v,u)
def ConnectedWithout (edges : List Edge) (removed : Edge → Prop) (u v : Int) : Prop :=
  clos_refl_trans (EdgePresent edges removed) u v
def CanonicalEdge (e : Edge) : Edge := (min e.1 e.2,max e.1 e.2)
def SimpleUndirectedEdges (edges : List Edge) : Prop :=
  (∀ e,e ∈ edges → e.1 ≠ e.2) ∧ (edges.map CanonicalEdge).Nodup
def ConnectedDiscoveryPrefix (edges : List Edge) (discovered : List Int) : Prop :=
  ∀ q,0 < q ∧ q < Zlength discovered → ∃ p,0 ≤ p ∧ p < q ∧
    ((Znth q discovered 0+1,Znth p discovered 0+1) ∈ edges ∨ (Znth p discovered 0+1,Znth q discovered 0+1) ∈ edges)
def TreeAttachmentCut (edges : List Edge) : Prop :=
  ∀ discovered fresh parent neighbor,discovered.Nodup → ConnectedDiscoveryPrefix edges discovered →
    fresh ∉ discovered → parent ∈ discovered →
    ((fresh+1,parent+1) ∈ edges ∨ (parent+1,fresh+1) ∈ edges) →
    ((fresh+1,neighbor+1) ∈ edges ∨ (neighbor+1,fresh+1) ∈ edges) → neighbor ≠ parent → neighbor ∉ discovered++[fresh]
def CurrentEdgeFresh (edges : List Edge) (index : Int) : Prop :=
  0 ≤ index ∧ index < Zlength edges → let e:=Znth index edges (0,0)
    e.1 ≠ e.2 ∧ CanonicalEdge e ∉ (sublist 0 index edges).map CanonicalEdge
noncomputable def ValidRemoval (n k : Int) (edges : List Edge) (removed : Edge → Prop) : Prop :=
  (∀ e,removed e → e ∈ edges) ∧
    ((((Finset.Icc 1 n).product (Finset.Icc 1 n)).filter removed).card:Int)=k
noncomputable def CutHasMinimumComponent (n x : Int) (edges : List Edge) (removed : Edge → Prop) : Prop :=
  min_value_of_subset (· ≤ ·) (fun candidate : Int×Int=>(1 ≤ candidate.1 ∧ candidate.1 ≤ n) ∧
    candidate.2=(((Finset.Icc 1 n).filter (ConnectedWithout edges removed candidate.1)).card:Int)) Prod.snd x
noncomputable def Spec (n k : Int) (edges : List Edge) (out : Int) : Prop :=
  max_value_of_subset (· ≤ ·) (fun candidate : (Edge → Prop)×Int=>
    ValidRemoval n k edges candidate.1 ∧ CutHasMinimumComponent n candidate.2 edges candidate.1) Prod.snd out
noncomputable def ThresholdFeasible (n k : Int) (edges : List Edge) (minimum : Int) : Prop :=
  ∃ optimum,Spec n k edges optimum ∧ minimum ≤ optimum

def AdjacencyNext (next_data : List Int) (a b : Int) : Prop :=
  (0 ≤ a ∧ a < Zlength next_data) ∧ b=Znth a next_data (-1)
def AdjacencySlot (head_data next_data : List Int) (u slot : Int) : Prop :=
  (0 ≤ u ∧ u < Zlength head_data) ∧ (0 ≤ slot ∧ slot < Zlength next_data) ∧
    clos_refl_trans (AdjacencyNext next_data) (Znth u head_data (-1)) slot

def AdjacencyBuildState (n : Int) (edges : List Edge) (done : Int) (head_data to_data next_data : List Int) : Prop :=
  (0 ≤ done ∧ done ≤ Zlength edges) ∧ Zlength head_data=n ∧ Zlength to_data=2*done ∧ Zlength next_data=2*done ∧
  (∀ u,0 ≤ u ∧ u < n → Znth u head_data (-1)= -1 ∨ (0 ≤ Znth u head_data (-1) ∧ Znth u head_data (-1) < 2*done)) ∧
  (∀ slot,0 ≤ slot ∧ slot < 2*done → (0 ≤ Znth slot to_data 0 ∧ Znth slot to_data 0 < n) ∧
    (Znth slot next_data (-1)= -1 ∨ (0 ≤ Znth slot next_data (-1) ∧ Znth slot next_data (-1) < slot))) ∧
  (∀ u v,(0 ≤ u ∧ u < n) → (0 ≤ v ∧ v < n) →
    (((u+1,v+1) ∈ sublist 0 done edges ∨ (v+1,u+1) ∈ sublist 0 done edges) ↔
      ∃ slot,AdjacencySlot head_data next_data u slot ∧ Znth slot to_data 0=v)) ∧
  ∀ u s t,AdjacencySlot head_data next_data u s → AdjacencySlot head_data next_data u t →
    Znth s to_data 0=Znth t to_data 0 → s=t

def AdjacencyModel (n : Int) (edges : List Edge) (head_data to_data next_data : List Int) : Prop :=
  Zlength head_data=n ∧ Zlength to_data=2*n-2 ∧ Zlength next_data=2*n-2 ∧ Zlength edges=n-1 ∧
  (∀ u,0 ≤ u ∧ u < n → Znth u head_data (-1)= -1 ∨ (0 ≤ Znth u head_data (-1) ∧ Znth u head_data (-1) < 2*n-2)) ∧
  (∀ slot,0 ≤ slot ∧ slot < 2*n-2 → (0 ≤ Znth slot to_data 0 ∧ Znth slot to_data 0 < n) ∧
    (Znth slot next_data (-1)= -1 ∨ (0 ≤ Znth slot next_data (-1) ∧ Znth slot next_data (-1) < slot))) ∧
  (∀ u v,(0 ≤ u ∧ u < n) → (0 ≤ v ∧ v < n) →
    (((u+1,v+1) ∈ edges ∨ (v+1,u+1) ∈ edges) ↔ ∃ slot,AdjacencySlot head_data next_data u slot ∧ Znth slot to_data 0=v)) ∧
  ∀ u s t,AdjacencySlot head_data next_data u s → AdjacencySlot head_data next_data u t →
    Znth s to_data 0=Znth t to_data 0 → s=t

def TraversalState (n : Int) (edges : List Edge) (processed : Int) (order_data : List Int) (parent_cells : List (Option Int)) : Prop :=
  Zlength parent_cells=n ∧ (0 ≤ processed ∧ processed ≤ Zlength order_data) ∧ (1 ≤ Zlength order_data ∧ Zlength order_data ≤ n) ∧
  order_data.Nodup ∧ Znth 0 order_data 0=0 ∧
  (∀ q,0 ≤ q ∧ q < Zlength order_data → let v:=Znth q order_data 0
    (0 ≤ v ∧ v < n) ∧ ∃ p,Znth v parent_cells none=some p ∧
      ((q=0 ∧ p= -1) ∨ ∃ pp,0 ≤ pp ∧ pp < q ∧ p=Znth pp order_data 0 ∧
        ((v+1,p+1) ∈ edges ∨ (p+1,v+1) ∈ edges))) ∧
  (∀ q neighbor,(0 ≤ q ∧ q < processed) →
    ((Znth q order_data 0+1,neighbor+1) ∈ edges ∨ (neighbor+1,Znth q order_data 0+1) ∈ edges) → neighbor ∈ order_data) ∧
  ∀ q neighbor p,(processed < q ∧ q < Zlength order_data) → Znth (Znth q order_data 0) parent_cells none=some p →
    ((Znth q order_data 0+1,neighbor+1) ∈ edges ∨ (neighbor+1,Znth q order_data 0+1) ∈ edges) → neighbor ≠ p → neighbor ∉ order_data

def TraversalEntryState (n : Int) (edges : List Edge) (processed : Int) (order_data : List Int) (parent_cells : List (Option Int)) : Prop :=
  TraversalState n edges processed order_data parent_cells ∧
  (processed < Zlength order_data → let v:=Znth processed order_data 0
    ∃ p,Znth v parent_cells none=some p ∧ ∀ neighbor,
      ((v+1,neighbor+1) ∈ edges ∨ (neighbor+1,v+1) ∈ edges) → neighbor ≠ p → neighbor ∉ order_data)

def TraversalAdjState (n : Int) (edges : List Edge) (processed : Int) (order_data : List Int) (parent_cells : List (Option Int))
    (head_data to_data next_data : List Int) (v p cursor : Int) : Prop :=
  TraversalState n edges processed order_data parent_cells ∧ (-1 ≤ cursor ∧ cursor < 2*n-2) ∧ (0 ≤ v ∧ v < n) ∧
  Znth v parent_cells none=some p ∧ (cursor= -1 ∨ AdjacencySlot head_data next_data v cursor) ∧
  (∀ slot,AdjacencySlot head_data next_data v slot → (cursor= -1 ∨ ¬clos_refl_trans (AdjacencyNext next_data) cursor slot) → Znth slot to_data 0 ∈ order_data) ∧
  (∀ slot,AdjacencySlot head_data next_data v slot → clos_refl_trans (AdjacencyNext next_data) cursor slot → Znth slot to_data 0 ≠ p → Znth slot to_data 0 ∉ order_data) ∧
  (cursor ≠ -1 → 0 ≤ Znth cursor to_data 0 ∧ Znth cursor to_data 0 < n) ∧
  (cursor ≠ -1 → Znth cursor to_data 0 ≠ p → Znth cursor to_data 0 ∉ order_data ∧ Zlength order_data < n) ∧
  (cursor= -1 → ∀ neighbor,((v+1,neighbor+1) ∈ edges ∨ (neighbor+1,v+1) ∈ edges) → neighbor ∈ order_data)

def RootedOrderModel (n : Int) (edges : List Edge) (parent_data order_data : List Int) : Prop :=
  1 ≤ n ∧ Zlength parent_data=n ∧ Zlength order_data=n ∧ order_data.Perm ((List.range n.toNat).map Int.ofNat) ∧
  Znth 0 order_data 0=0 ∧ Znth 0 parent_data (-1)= -1 ∧
  ∀ q,1 ≤ q ∧ q < n → ∃ pp,0 ≤ pp ∧ pp < q ∧ Znth (Znth q order_data 0) parent_data (-1)=Znth pp order_data 0 ∧
    ((Znth q order_data 0+1,Znth pp order_data 0+1) ∈ edges ∨ (Znth pp order_data 0+1,Znth q order_data 0+1) ∈ edges)
def CutScanNodeBounds (n cursor : Int) (parent_data order_data sizes : List Int) : Prop :=
  Zlength sizes=n ∧ (∀ v,0 ≤ v ∧ v < n → 0 ≤ Znth v sizes 0 ∧ Znth v sizes 0 ≤ n) ∧
  (0 ≤ cursor → let v:=Znth cursor order_data 0
    Znth v parent_data (-1) ≥ 0 → Znth (Znth v parent_data (-1)) sizes 0+Znth v sizes 0 ≤ n)
def CutScanStep (n minimum cursor components : Int) (parent_data order_data sizes : List Int)
    (next_components : Int) (next_sizes : List Int) : Prop :=
  let v:=Znth cursor order_data 0
  ∃ cut_sizes,
    ((Znth v sizes 0 ≥ minimum ∧ next_components=components+1 ∧ cut_sizes=replace_Znth v 0 sizes) ∨
     (Znth v sizes 0 < minimum ∧ next_components=components ∧ cut_sizes=sizes)) ∧
    ((Znth v parent_data (-1) ≥ 0 ∧ next_sizes=replace_Znth (Znth v parent_data (-1))
       (Znth (Znth v parent_data (-1)) cut_sizes 0+Znth v cut_sizes 0) cut_sizes) ∨
     (Znth v parent_data (-1) < 0 ∧ next_sizes=cut_sizes)) ∧
    CutScanNodeBounds n (cursor-1) parent_data order_data next_sizes
inductive ReverseCutScan (n minimum : Int) (parent_data order_data : List Int) : Int → Int → List Int → Int → List Int → Prop where
  | done (components sizes) : CutScanNodeBounds n (-1) parent_data order_data sizes →
      ReverseCutScan n minimum parent_data order_data (-1) components sizes components sizes
  | step {cursor components sizes next_components next_sizes final_components final_sizes} :
      0 ≤ cursor → CutScanNodeBounds n cursor parent_data order_data sizes →
      CutScanStep n minimum cursor components parent_data order_data sizes next_components next_sizes →
      ReverseCutScan n minimum parent_data order_data (cursor-1) next_components next_sizes final_components final_sizes →
      ReverseCutScan n minimum parent_data order_data cursor components sizes final_components final_sizes
noncomputable def CutScanReady (n k : Int) (edges : List Edge) (parent_data order_data : List Int) : Prop :=
  ∀ minimum sizes,(1 ≤ minimum ∧ minimum ≤ n) → Zlength sizes=n → (∀ v,0 ≤ v ∧ v < n → Znth v sizes 0=1) →
    ∃ fc fs,ReverseCutScan n minimum parent_data order_data (n-1) 0 sizes fc fs ∧
      (0 ≤ fc ∧ fc ≤ n) ∧ Zlength fs=n ∧ (∀ v,0 ≤ v ∧ v < n → 0 ≤ Znth v fs 0 ∧ Znth v fs 0 ≤ n) ∧
      (fc ≥ k+1 ↔ ThresholdFeasible n k edges minimum)
def FreshSizeCells (n : Int) (cells : List (Option Int)) : Prop := cells=List.replicate n.toNat none
def SizeInitializationState (n cursor : Int) (initialized : List Int) : Prop :=
  (0 ≤ cursor ∧ cursor ≤ n) ∧ Zlength initialized=cursor ∧ ∀ j,0 ≤ j ∧ j < cursor → Znth j initialized 0=1
noncomputable def Pre (n k : Int) (edges : List Edge) : Prop :=
  (1 ≤ k ∧ k < n) ∧ n ≤ 100000 ∧ Zlength edges=n-1 ∧
  List.Forall (fun e=>(1 ≤ e.1 ∧ e.1 ≤ n) ∧ (1 ≤ e.2 ∧ e.2 ≤ n)) edges ∧
  SimpleUndirectedEdges edges ∧ TreeAttachmentCut edges ∧ (∀ index,CurrentEdgeFresh edges index) ∧
  (∀ v,1 ≤ v ∧ v ≤ n → ConnectedWithout edges (fun _=>False) 1 v) ∧
  (∃ optimum,Spec n k edges optimum ∧ (1 ≤ optimum ∧ optimum ≤ n/(k+1))) ∧
  ∀ parent_data order_data,RootedOrderModel n edges parent_data order_data → CutScanReady n k edges parent_data order_data
noncomputable def CutScanState (n k : Int) (edges : List Edge) (minimum cursor components : Int) (parent_data order_data sizes : List Int) : Prop :=
  (-1 ≤ cursor ∧ cursor < n) ∧ (0 ≤ components ∧ components ≤ n-1-cursor) ∧
  Zlength parent_data=n ∧ Zlength order_data=n ∧ RootedOrderModel n edges parent_data order_data ∧
  CutScanNodeBounds n cursor parent_data order_data sizes ∧
  ∃ fc fs,ReverseCutScan n minimum parent_data order_data cursor components sizes fc fs ∧
    (0 ≤ fc ∧ fc ≤ n) ∧ Zlength fs=n ∧ (∀ v,0 ≤ v ∧ v < n → 0 ≤ Znth v fs 0 ∧ Znth v fs 0 ≤ n) ∧
    (fc ≥ k+1 ↔ ThresholdFeasible n k edges minimum)
noncomputable def SearchState (n k : Int) (edges : List Edge) (lo hi best : Int) : Prop :=
  (1 ≤ lo ∧ lo ≤ n+1) ∧ (0 ≤ hi ∧ hi ≤ n) ∧ (1 ≤ best ∧ best ≤ n) ∧
  ∃ optimum,Spec n k edges optimum ∧ (1 ≤ optimum ∧ optimum ≤ n) ∧ (1 ≤ best ∧ best ≤ optimum) ∧
    ((lo ≤ optimum ∧ optimum ≤ hi) ∨ (best=optimum ∧ optimum < lo))

theorem nth_app_left {A : Type} (xs ys : List A) (i : Int) (d : A) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs++ys) d=Znth i xs d := ListLib.app_Znth1 d xs ys i hi
theorem nth_snoc {A : Type} (xs : List A) (x d : A) : Znth (Zlength xs) (xs++[x]) d=x := by
  rw[app_Znth2 d xs [x] _ (le_refl _),Int.sub_self,Znth0_cons]
theorem size_init_step (n cursor : Int) (initialized : List Int) (hs : SizeInitializationState n cursor initialized)
    (hc : cursor < n) : SizeInitializationState n (cursor+1) (initialized++[1]) := by
  refine ⟨by have hb:=hs.1;omega,by rw[Zlength_app,Zlength_cons,Zlength_nil,hs.2.1];omega,?_⟩
  intro j hj
  by_cases hb : j < cursor
  · rw[nth_app_left initialized [1] j 0 (by rw[hs.2.1];exact ⟨hj.1,hb⟩)]
    exact hs.2.2 j ⟨hj.1,hb⟩
  · have he : j=Zlength initialized := by have hl:=hs.2.1;omega
    rw[he,nth_snoc]
theorem size_init_finish (n cursor : Int) (initialized : List Int) (hs : SizeInitializationState n cursor initialized)
    (hc : n ≤ cursor) : cursor=n ∧ Zlength initialized=n ∧ ∀ j,0 ≤ j ∧ j < n → Znth j initialized 0=1 := by
  have he : cursor=n := by have hb:=hs.1;omega
  exact ⟨he,hs.2.1.trans he,fun j hj=>hs.2.2 j (he.symm ▸ hj)⟩
theorem cut_initial_bound (n k : Int) (edges : List Edge) (parents order sizes : List Int)
    (hp : Pre n k edges) (hr : RootedOrderModel n edges parents order)
    (hones : ∀ v,0 ≤ v ∧ v < n → Znth v sizes 0=1)
    (hb : ∀ j,0 ≤ j ∧ j < n → ((0 ≤ Znth j order 0 ∧ Znth j order 0 < n) ∧ -1 ≤ Znth j parents 0) ∧ Znth j parents 0 < n) :
    0 ≤ n-1 → Znth (Znth (n-1) order 0) parents (-1) ≥ 0 →
      Znth (Znth (Znth (n-1) order 0) parents (-1)) sizes 0+Znth (Znth (n-1) order 0) sizes 0 ≤ n := by
  intro hn hparent
  have hkn:=hp.1
  have hv:=(hb (n-1) (by omega)).1.1
  have hpb:=(hb (Znth (n-1) order 0) hv).2
  have hd:=Znth_indep parents (Znth (n-1) order 0) (-1) 0 (by rw[hr.2.1];exact hv)
  rw[hones _ (by omega),hones _ hv]
  omega
theorem cut_initial (n k minimum : Int) (edges : List Edge) (parents order sizes : List Int)
    (hp : Pre n k edges) (hr : RootedOrderModel n edges parents order)
    (hb : ∀ j,0 ≤ j ∧ j < n → ((0 ≤ Znth j order 0 ∧ Znth j order 0 < n) ∧ -1 ≤ Znth j parents 0) ∧ Znth j parents 0 < n)
    (hm : 1 ≤ minimum ∧ minimum ≤ n) (hl : Zlength sizes=n) (hones : ∀ v,0 ≤ v ∧ v < n → Znth v sizes 0=1) :
    CutScanState n k edges minimum (n-1) 0 parents order sizes := by
  have hn:=hr.1
  obtain ⟨fc,fs,hscan,hfc,hfl,hfb,hth⟩:=hp.2.2.2.2.2.2.2.2.2 parents order hr minimum sizes hm hl hones
  refine ⟨by omega,by omega,hr.2.1,hr.2.2.1,hr,⟨hl,?_,cut_initial_bound n k edges parents order sizes hp hr hones hb⟩,fc,fs,hscan,hfc,hfl,hfb,hth⟩
  intro v hv;rw[hones v hv];omega
theorem cut_finish (n k minimum cursor components : Int) (edges : List Edge) (parents order sizes : List Int)
    (hc : cursor < 0) (hs : CutScanState n k edges minimum cursor components parents order sizes) :
    components ≥ k+1 ↔ ThresholdFeasible n k edges minimum := by
  obtain ⟨hb,_,_,_,_,_,fc,fs,hscan,_,_,_,hth⟩:=hs
  have he : cursor= -1 := by omega
  subst cursor
  cases hscan with
  | done _ _ hb => exact hth
  | step hn _ _ _ => omega

theorem spec_unique (n k : Int) (edges : List Edge) (a b : Int) (ha : Spec n k edges a) (hb : Spec n k edges b) : a=b := by
  obtain ⟨x,⟨hx,hmax⟩,hxa⟩:=ha
  obtain ⟨y,⟨hy,hmax'⟩,hyb⟩:=hb
  have hxy:=hmax y hy
  have hyx:=hmax' x hx
  dsimp only[Prod.snd] at hxy hyx hxa hyb
  omega

theorem search_initial (n k : Int) (edges : List Edge) (hp : Pre n k edges) : SearchState n k edges 1 (Z.quot n (k+1)) 1 := by
  have hkn:=hp.1
  obtain ⟨opt,hs,hopt⟩:=hp.2.2.2.2.2.2.2.2.1
  have hdiv : Z.quot n (k+1)=n/(k+1) := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hdiv]
  have hle : n/(k+1) ≤ n := Int.ediv_le_self (k+1) (by omega)
  refine ⟨by omega,by omega,by omega,opt,hs,by omega,by omega,Or.inl ⟨hopt.1,hopt.2⟩⟩
theorem midpoint_bounds (lo hi : Int) (hlo : 0 ≤ lo) (hle : lo ≤ hi) :
    lo ≤ Z.quot (lo+hi) 2 ∧ Z.quot (lo+hi) 2 ≤ hi := by
  have hd : Z.quot (lo+hi) 2=(lo+hi)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[hd]
  omega
theorem search_finish (n k lo hi best : Int) (edges : List Edge) (hs : SearchState n k edges lo hi best)
    (hc : hi < lo) : Spec n k edges best := by
  obtain ⟨_,_,_,opt,hopt,_,_,hinterval⟩:=hs
  rcases hinterval with ⟨hl,hh⟩|⟨hb,hl⟩
  · omega
  · rw[hb];exact hopt

def ValidHeads (heads next : List Int) : Prop := ∀ u,0 ≤ u ∧ u < Zlength heads →
  Znth u heads (-1)= -1 ∨ (0 ≤ Znth u heads (-1) ∧ Znth u heads (-1) < Zlength next)
def DescendingNext (next : List Int) : Prop := ∀ s,0 ≤ s ∧ s < Zlength next →
  Znth s next (-1)= -1 ∨ (0 ≤ Znth s next (-1) ∧ Znth s next (-1) < s)

theorem reach_old_app (next tail : List Int) (a b : Int) (h : clos_refl_trans (AdjacencyNext next) a b) :
    clos_refl_trans (AdjacencyNext (next++tail)) a b := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0,rfl⟩
  | hstep a m b hs ht ih =>
    apply clos_refl_trans_cons (y:=m) ?_ ih
    refine ⟨?_,?_⟩
    · have hb:=hs.1;have hn:=Zlength_nonneg tail;rw[Zlength_app];omega
    · rw[nth_app_left next tail a (-1) hs.1];exact hs.2

theorem reach_bounds (next : List Int) (a b : Int) (hd : DescendingNext next)
    (h : clos_refl_trans (AdjacencyNext next) a b) (ha : a= -1 ∨ (0 ≤ a ∧ a < Zlength next)) :
    b= -1 ∨ (0 ≤ b ∧ b < Zlength next) := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ha
  | hstep a m b hs ht ih =>
    apply ih
    have hb:=hd a hs.1
    rcases hb with hb|hb
    · exact Or.inl (hs.2.trans hb)
    · right;have he:=hs.2;have hb':=hs.1;omega

theorem reach_app_old (next tail : List Int) (a b : Int) (hd : DescendingNext next)
    (h : clos_refl_trans (AdjacencyNext (next++tail)) a b) (ha : a= -1 ∨ (0 ≤ a ∧ a < Zlength next)) :
    clos_refl_trans (AdjacencyNext next) a b := by
  induction h using clos_refl_trans_induction_1n with
  | hrefl a => exact ⟨0,rfl⟩
  | hstep a m b hs ht ih =>
    have hb : 0 ≤ a ∧ a < Zlength next := by have hb:=hs.1;rcases ha with ha|ha;omega;exact ha
    have he : m=Znth a next (-1) := by have he:=hs.2;rw[nth_app_left next tail a (-1) hb] at he;exact he
    apply clos_refl_trans_cons (y:=m) ⟨hb,he⟩
    apply ih
    rcases hd a hb with hm|hm
    · exact Or.inl (he.trans hm)
    · exact Or.inr (by omega)

theorem push_heads_valid (heads next : List Int) (u : Int) (hh : ValidHeads heads next)
    (hu : 0 ≤ u ∧ u < Zlength heads) :
    ValidHeads (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) := by
  intro x hx
  rw[Zlength_replace_Znth] at hx
  by_cases he : u=x
  · subst x
    rw[Znth_replace_Znth_Same (-1) heads u (Zlength next) hu]
    right;rw[Zlength_app,Zlength_cons,Zlength_nil];exact ⟨Zlength_nonneg _,by omega⟩
  · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx he]
    rcases hh x hx with hz|hb
    · exact Or.inl hz
    · right;rw[Zlength_app,Zlength_cons,Zlength_nil];omega

theorem push_next_descending (heads next : List Int) (u : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0 ≤ u ∧ u < Zlength heads) : DescendingNext (next++[Znth u heads (-1)]) := by
  intro s hs
  rw[Zlength_app,Zlength_cons,Zlength_nil] at hs
  by_cases hb : s < Zlength next
  · rw[nth_app_left next _ s (-1) ⟨hs.1,hb⟩];exact hd s ⟨hs.1,hb⟩
  · have he : s=Zlength next := by omega
    rw[he,nth_snoc]
    exact hh u hu

theorem slot_push (heads next : List Int) (u x slot : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0 ≤ u ∧ u < Zlength heads) :
    AdjacencySlot (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) x slot ↔
    AdjacencySlot heads next x slot ∨ (x=u ∧ slot=Zlength next) := by
  have hn : 0 ≤ Zlength next := Zlength_nonneg next
  have heq : Znth u (replace_Znth u (Zlength next) heads) (-1)=Zlength next :=
    Znth_replace_Znth_Same (-1) heads u (Zlength next) hu
  have step : AdjacencyNext (next++[Znth u heads (-1)]) (Zlength next) (Znth u heads (-1)) :=
    ⟨by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,(nth_snoc next _ (-1)).symm⟩
  constructor
  · rintro ⟨hx,hs,hp⟩
    rw[Zlength_replace_Znth] at hx
    by_cases hxu : x=u
    · subst x;rw[heq] at hp
      rcases clos_refl_trans_cases Int _ hp with he|⟨m,hm,ht⟩
      · exact Or.inr ⟨rfl,he.symm⟩
      · have hm' : m=Znth u heads (-1) := hm.2.trans step.2.symm
        rw[hm'] at ht
        have hold:=reach_app_old next _ _ slot hd ht (hh u hu)
        have hslot:=reach_bounds next _ slot hd hold (hh u hu)
        exact Or.inl ⟨hu,by rcases hslot with hslot|hslot;have hb:=hs.1;omega;exact hslot,hold⟩
    · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx (Ne.symm hxu)] at hp
      have hold:=reach_app_old next _ _ slot hd hp (hh x hx)
      have hslot:=reach_bounds next _ slot hd hold (hh x hx)
      exact Or.inl ⟨hx,by rcases hslot with hslot|hslot;have hb:=hs.1;omega;exact hslot,hold⟩
  · rintro (⟨hx,hs,hp⟩|⟨hxu,hslot⟩)
    · refine ⟨by rw[Zlength_replace_Znth];exact hx,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,?_⟩
      by_cases he : x=u
      · subst x;rw[heq]
        exact clos_refl_trans_cons step (reach_old_app next _ _ _ hp)
      · rw[Znth_replace_Znth_Diff (-1) heads u x (Zlength next) hu hx (Ne.symm he)]
        exact reach_old_app next _ _ _ hp
    · rw[hxu,hslot]
      exact ⟨by rw[Zlength_replace_Znth];exact hu,by rw[Zlength_app,Zlength_cons,Zlength_nil];omega,
        by rw[heq];exact ⟨0,rfl⟩⟩

theorem nth_pair_first {A : Type} (xs : List A) (a b d : A) : Znth (Zlength xs) (xs++[a,b]) d=a := by
  rw[app_Znth2 d xs [a,b] _ (le_refl _),Int.sub_self,Znth0_cons]
theorem nth_pair_second {A : Type} (xs : List A) (a b d : A) : Znth (Zlength xs+1) (xs++[a,b]) d=b := by
  rw[app_Znth2 d xs [a,b] _ (by omega),show Zlength xs+1-Zlength xs=1 by omega]
  rfl

theorem slot_push_two (heads next : List Int) (u v x slot : Int) (hh : ValidHeads heads next) (hd : DescendingNext next)
    (hu : 0 ≤ u ∧ u < Zlength heads) (hv : 0 ≤ v ∧ v < Zlength heads) :
    AdjacencySlot (replace_Znth v (Zlength next+1) (replace_Znth u (Zlength next) heads))
      (next++[Znth u heads (-1),Znth v (replace_Znth u (Zlength next) heads) (-1)]) x slot ↔
    AdjacencySlot heads next x slot ∨ (x=u ∧ slot=Zlength next) ∨ (x=v ∧ slot=Zlength next+1) := by
  have h1:=push_heads_valid heads next u hh hu
  have d1:=push_next_descending heads next u hh hd hu
  have hv' : 0 ≤ v ∧ v < Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv
  have h2:=slot_push (replace_Znth u (Zlength next) heads) (next++[Znth u heads (-1)]) v x slot h1 d1 hv'
  have hlen : Zlength (next++[Znth u heads (-1)])=Zlength next+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  rw[hlen,List.append_assoc,slot_push heads next u x slot hh hd hu,or_assoc] at h2
  exact h2

theorem prefix_step {A : Type} (xs : List A) (d : A) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) :
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs d] := by
  rw[sublist_split 0 (i+1) i xs (by omega) (by omega),sublist_single d i xs hi]

theorem canonical_swap (u v : Int) : CanonicalEdge (u,v)=CanonicalEdge (v,u) := by
  dsimp only[CanonicalEdge]
  rw[_root_.min_comm,_root_.max_comm]

theorem adjacency_extend (n i u v : Int) (edges : List Edge) (heads tos next : List Int) (d : Edge)
    (hi : 0 ≤ i ∧ i < Zlength edges) (hedge : Znth i edges d=(u+1,v+1))
    (hu : 0 ≤ u ∧ u < n) (hv : 0 ≤ v ∧ v < n) (hf : CurrentEdgeFresh edges i)
    (hs : AdjacencyBuildState n edges i heads tos next) :
    AdjacencyBuildState n edges (i+1) (replace_Znth v (2*i+1) (replace_Znth u (2*i) heads))
      (tos++[v,u]) (next++[Znth u heads (-1),Znth v (replace_Znth u (2*i) heads) (-1)]) := by
  obtain ⟨hib,hhl,htl,hnl,hh,hb,he,hunique⟩:=hs
  have hf':=hf hi
  rw[Znth_indep edges i (0,0) d hi,hedge] at hf'
  have huv : u ≠ v := by intro he;apply hf'.1;exact congrArg (fun x=>x+1) he
  have hno : ¬((u+1,v+1) ∈ sublist 0 i edges ∨ (v+1,u+1) ∈ sublist 0 i edges) := by
    rintro (h|h)
    · exact hf'.2 (List.mem_map_of_mem h)
    · apply hf'.2
      rw[canonical_swap]
      exact List.mem_map_of_mem h
  have hheads : ValidHeads heads next := by intro x hx;rw[hhl] at hx;rw[hnl];exact hh x hx
  have hdesc : DescendingNext next := by intro s hs;rw[hnl] at hs;exact (hb s hs).2
  have hu' : 0 ≤ u ∧ u < Zlength heads := by rw[hhl];exact hu
  have hv' : 0 ≤ v ∧ v < Zlength heads := by rw[hhl];exact hv
  let h1:=replace_Znth u (2*i) heads
  let h2:=replace_Znth v (2*i+1) h1
  let n2:=next++[Znth u heads (-1),Znth v h1 (-1)]
  have hn2 : Zlength n2=2*i+2 := by dsimp only[n2];rw[Zlength_app,Zlength_cons,Zlength_cons,Zlength_nil,hnl];omega
  have hh2 : Zlength h2=n := by dsimp only[h2,h1];rw[Zlength_replace_Znth,Zlength_replace_Znth,hhl]
  have hslot : ∀ x s,AdjacencySlot h2 n2 x s ↔ AdjacencySlot heads next x s ∨ (x=u ∧ s=2*i) ∨ (x=v ∧ s=2*i+1) := by
    intro x s
    have h:=slot_push_two heads next u v x s hheads hdesc hu' hv'
    rw[hnl] at h
    exact h
  have hheads2 : ValidHeads h2 n2 := by
    have hfirst:=push_heads_valid heads next u hheads hu'
    have hv1 : 0 ≤ v ∧ v < Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv'
    have hsecond:=push_heads_valid _ _ v hfirst hv1
    have hlen : Zlength (next++[Znth u heads (-1)])=2*i+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil,hnl];omega
    rw[hlen,hnl,List.append_assoc] at hsecond
    exact hsecond
  have hdesc2 : DescendingNext n2 := by
    have hfirst:=push_heads_valid heads next u hheads hu'
    have dfirst:=push_next_descending heads next u hheads hdesc hu'
    have hv1 : 0 ≤ v ∧ v < Zlength (replace_Znth u (Zlength next) heads) := by rw[Zlength_replace_Znth];exact hv'
    have hsecond:=push_next_descending _ _ v hfirst dfirst hv1
    rw[hnl,List.append_assoc] at hsecond
    exact hsecond
  have hreadold : ∀ s,0 ≤ s ∧ s < 2*i → Znth s (tos++[v,u]) 0=Znth s tos 0 := by
    intro s hs;exact nth_app_left tos [v,u] s 0 (by rw[htl];exact hs)
  have hreadu : Znth (2*i) (tos++[v,u]) 0=v := by rw[← htl,nth_pair_first]
  have hreadv : Znth (2*i+1) (tos++[v,u]) 0=u := by rw[← htl,nth_pair_second]
  have hpfx : sublist 0 (i+1) edges=sublist 0 i edges++[(u+1,v+1)] := by rw[prefix_step edges d i hi,hedge]
  have no_old_uv : ∀ s,AdjacencySlot heads next u s → Znth s tos 0 ≠ v := by
    intro s hs heq;exact hno ((he u v hu hv).mpr ⟨s,hs,heq⟩)
  have no_old_vu : ∀ s,AdjacencySlot heads next v s → Znth s tos 0 ≠ u := by
    intro s hs heq;exact hno (Or.symm ((he v u hv hu).mpr ⟨s,hs,heq⟩))
  change AdjacencyBuildState n edges (i+1) h2 (tos++[v,u]) n2
  refine ⟨by omega,hh2,by rw[Zlength_app,Zlength_cons,Zlength_cons,Zlength_nil,htl];omega,by omega,?_,?_,?_,?_⟩
  · intro x hx
    have h:=hheads2 x (by rw[hh2];exact hx)
    rw[hn2] at h
    convert h using 2 <;> omega
  · intro s hs
    refine ⟨?_,hdesc2 s (by rw[hn2];omega)⟩
    by_cases hsold : s < 2*i
    · rw[hreadold s (by omega)];exact (hb s (by omega)).1
    · have hcases : s=2*i ∨ s=2*i+1 := by omega
      rcases hcases with hs|hs
      · rw[hs,hreadu];exact hv
      · rw[hs,hreadv];exact hu
  · intro x y hx hy
    rw[hpfx,List.mem_append,List.mem_singleton,List.mem_append,List.mem_singleton]
    constructor
    · rintro ((hold|hnew)|(hold|hnew))
      · obtain ⟨s,hs,hread⟩:=(he x y hx hy).mp (Or.inl hold)
        exact ⟨s,(hslot x s).mpr (Or.inl hs),(hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb)).trans hread⟩
      · have hxy:=Prod.mk.inj hnew
        have hxu : x=u := by omega
        have hyv : y=v := by omega
        rw[hxu,hyv]
        exact ⟨2*i,(hslot u (2*i)).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),hreadu⟩
      · obtain ⟨s,hs,hread⟩:=(he x y hx hy).mp (Or.inr hold)
        exact ⟨s,(hslot x s).mpr (Or.inl hs),(hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb)).trans hread⟩
      · have hxy:=Prod.mk.inj hnew
        have hxv : x=v := by omega
        have hyu : y=u := by omega
        rw[hxv,hyu]
        exact ⟨2*i+1,(hslot v (2*i+1)).mpr (Or.inr (Or.inr ⟨rfl,rfl⟩)),hreadv⟩
    · rintro ⟨s,hs,hread⟩
      rcases (hslot x s).mp hs with hold|⟨hxu,hsu⟩|⟨hxv,hsv⟩
      · rw[hreadold s (by have hb:=hold.2.1;rw[hnl] at hb;exact hb)] at hread
        rcases (he x y hx hy).mpr ⟨s,hold,hread⟩ with h|h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rw[hsu,hreadu] at hread
        exact Or.inl (Or.inr (by rw[hxu,← hread]))
      · rw[hsv,hreadv] at hread
        exact Or.inr (Or.inr (by rw[hxv,← hread]))
  · intro x s t hs ht heq
    rcases (hslot x s).mp hs with hs|⟨hxu,hsu⟩|⟨hxv,hsv⟩ <;>
      rcases (hslot x t).mp ht with ht|⟨hxu',htu⟩|⟨hxv',htv⟩
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact hunique x s t hs ht heq
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),htu,hreadu] at heq
      exact False.elim (no_old_uv s (hxu' ▸ hs) heq)
    · rw[hreadold s (by have hb:=hs.2.1;rw[hnl] at hb;exact hb),htv,hreadv] at heq
      exact False.elim (no_old_vu s (hxv' ▸ hs) heq)
    · rw[hsu,hreadu,hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact False.elim (no_old_uv t (hxu ▸ ht) heq.symm)
    · omega
    · exact False.elim (huv (hxu.symm.trans hxv'))
    · rw[hsv,hreadv,hreadold t (by have hb:=ht.2.1;rw[hnl] at hb;exact hb)] at heq
      exact False.elim (no_old_vu t (hxv ▸ ht) heq.symm)
    · exact False.elim (huv (hxu'.symm.trans hxv))
    · omega

theorem adjacency_empty (n : Int) (edges : List Edge) (heads : List Int)
    (hn : 0 ≤ n) (hl : Zlength heads=n) (hv : ∀ u,0 ≤ u ∧ u < n → Znth u heads (-1)= -1) :
    AdjacencyBuildState n edges 0 heads [] [] := by
  refine ⟨⟨le_refl _,Zlength_nonneg edges⟩,hl,rfl,rfl,fun u hu=>Or.inl (hv u hu),?_,?_,?_⟩
  · intro s hs;omega
  · intro u v hu hv
    constructor
    · change ((u+1,v+1) ∈ ([] : List Edge) ∨ (v+1,u+1) ∈ ([] : List Edge)) → _
      intro h;rcases h with h|h <;> exact False.elim (List.not_mem_nil h)
    · rintro ⟨s,hs,_⟩;have hb:=hs.2.1;change 0 ≤ s ∧ s < 0 at hb;omega
  · intro u s t hs;have hb:=hs.2.1;change 0 ≤ s ∧ s < 0 at hb;omega

theorem adjacency_complete (n : Int) (edges : List Edge) (heads tos next : List Int)
    (hl : Zlength edges=n-1) (hs : AdjacencyBuildState n edges (n-1) heads tos next) :
    AdjacencyModel n edges heads tos next := by
  obtain ⟨_,hh,ht,hn,hb,hslots,he,hu⟩:=hs
  have heq : 2*(n-1)=2*n-2 := by omega
  rw[heq] at ht hn hb hslots
  rw[sublist_self edges (n-1) hl.symm] at he
  exact ⟨hh,ht,hn,hl,hb,hslots,he,hu⟩

theorem member_nth (xs : List Int) (x : Int) (hx : x ∈ xs) : ∃ i:Int,0 ≤ i ∧ i < Zlength xs ∧ Znth i xs 0=x := by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,?_,?_⟩
  · change (i:Int) < (xs.length:Int);omega
  · change xs.getD i 0=x
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    exact he

theorem bounded_nodup_perm (n : Int) (xs : List Int) (hn : 0 ≤ n) (hl : Zlength xs=n)
    (hd : xs.Nodup) (hb : ∀ i,0 ≤ i ∧ i < Zlength xs → 0 ≤ Znth i xs 0 ∧ Znth i xs 0 < n) :
    xs.Perm ((List.range n.toNat).map Int.ofNat) := by
  have hsub : xs ⊆ (List.range n.toNat).map Int.ofNat := by
    intro x hx
    obtain ⟨i,hi,hil,he⟩:=member_nth xs x hx
    have hb':=hb i ⟨hi,hil⟩
    rw[he] at hb'
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),by simp only[Int.ofNat_eq_coe];omega⟩
  apply (List.subperm_of_subset hd hsub).perm_of_length_le
  simp only[List.length_map,List.length_range]
  change (xs.length:Int)=n at hl
  omega

theorem bounded_nodup_complete (n : Int) (xs : List Int) (hn : 0 ≤ n) (hl : Zlength xs=n)
    (hd : xs.Nodup) (hb : ∀ i,0 ≤ i ∧ i < Zlength xs → 0 ≤ Znth i xs 0 ∧ Znth i xs 0 < n)
    (v : Int) (hv : 0 ≤ v ∧ v < n) : v ∈ xs := by
  apply (bounded_nodup_perm n xs hn hl hd hb).mem_iff.mpr
  exact List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr (by omega),by simp only[Int.ofNat_eq_coe];omega⟩

theorem adjacency_from_minus_one (heads next : List Int) (v s : Int)
    (hh : Znth v heads (-1)= -1) (hs : AdjacencySlot heads next v s) : False := by
  have hp:=hs.2.2
  rw[hh] at hp
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hstep,hrest⟩
  · have hb:=hs.2.1;omega
  · have hb:=hstep.1;omega

theorem traversal_adj_enter (n k processed v p : Int) (edges : List Edge) (order : List Int)
    (parents : List (Option Int)) (heads tos next : List Int)
    (hp : Pre n k edges) (ha : AdjacencyModel n edges heads tos next)
    (hs : TraversalEntryState n edges processed order parents) (hactive : processed < Zlength order)
    (hv : v=Znth processed order 0) (hparent : Znth v parents none=some p) :
    TraversalAdjState n edges processed order parents heads tos next v p (Znth v heads (-1)) := by
  obtain ⟨hh,ht,hn,he,hhb,hsb,hedge,hu⟩:=ha
  obtain ⟨htr,hentry⟩:=hs
  have htrcopy:=htr
  obtain ⟨hl,hproc,hol,hod,hor,hvertices,hclosed,hpending⟩:=htr
  obtain ⟨ep,hep,hfresh⟩:=hentry hactive
  rw[← hv,hparent] at hep
  have hep' : ep=p := (Option.some.inj hep).symm
  subst ep
  rw[← hv] at hfresh
  have hvb : 0 ≤ v ∧ v < n := by rw[hv];exact (hvertices processed ⟨hproc.1,hactive⟩).1
  have hshape:=hhb v hvb
  have hslot : Znth v heads (-1) ≠ -1 → AdjacencySlot heads next v (Znth v heads (-1)) := by
    intro hne
    exact ⟨by rw[hh];exact hvb,by rw[hn];rcases hshape with h|h;omega;exact h,⟨0,rfl⟩⟩
  have hslotedge : ∀ s,AdjacencySlot heads next v s →
      (v+1,Znth s tos 0+1) ∈ edges ∨ (Znth s tos 0+1,v+1) ∈ edges := by
    intro s hs
    have hb:=hs.2.1
    rw[hn] at hb
    exact (hedge v _ hvb (hsb s hb).1).mpr ⟨s,hs,rfl⟩
  have hbounds : ∀ q,0 ≤ q ∧ q < Zlength order → 0 ≤ Znth q order 0 ∧ Znth q order 0 < n :=
    fun q hq=>(hvertices q hq).1
  have htarget : Znth v heads (-1) ≠ -1 → 0 ≤ Znth (Znth v heads (-1)) tos 0 ∧ Znth (Znth v heads (-1)) tos 0 < n := by
    intro hne
    exact (hsb _ (by rcases hshape with h|h;omega;exact h)).1
  refine ⟨htrcopy,by rcases hshape with h|h <;> omega,hvb,hparent,?_,?_,?_,htarget,?_,?_⟩
  · rcases hshape with h|h
    · exact Or.inl h
    · exact Or.inr (hslot (by omega))
  · intro s hs hscanned
    rcases hscanned with h|h
    · exact False.elim (adjacency_from_minus_one heads next v s h hs)
    · exact False.elim (h hs.2.2)
  · intro s hs hreach hne
    exact hfresh _ (hslotedge s hs) hne
  · intro hne hnp
    have hf:=hfresh _ (hslotedge _ (hslot hne)) hnp
    refine ⟨hf,?_⟩
    by_contra hlen
    have heq : Zlength order=n := by omega
    exact hf (bounded_nodup_complete n order (by omega) heq hod hbounds _ (htarget hne))
  · intro hminus neighbor he
    have hnb : 0 ≤ neighbor ∧ neighbor < n := by
      have hb:=Unifysl.coq_list_forall_iff_forall_mem.mp hp.2.2.2.1
      rcases he with he|he
      · have h:=hb _ he;dsimp only[Prod.fst,Prod.snd] at h;omega
      · have h:=hb _ he;dsimp only[Prod.fst,Prod.snd] at h;omega
    obtain ⟨s,hs,_⟩:=(hedge v neighbor hvb hnb).mp he
    exact False.elim (adjacency_from_minus_one heads next v s hminus hs)

theorem root_traversal_entry (n k : Int) (edges : List Edge) (hp : Pre n k edges) :
    TraversalEntryState n edges 0 [0] (some (-1)::List.replicate (n-1).toNat none) := by
  have hkn:=hp.1
  have hloop:=hp.2.2.2.2.1.1
  have hone : Zlength ([0] : List Int)=1 := rfl
  constructor
  · refine ⟨?_,by rw[hone];omega,by rw[hone];omega,List.nodup_singleton 0,rfl,?_,?_,?_⟩
    · simp only[Zlength,List.length_cons,List.length_replicate,Int.ofNat_eq_coe];omega
    · intro q hq
      rw[hone] at hq
      have hq' : q=0 := by omega
      subst q
      exact ⟨by change 0 ≤ 0 ∧ 0 < n;omega,-1,rfl,Or.inl ⟨rfl,rfl⟩⟩
    · intro q neighbor hq;omega
    · intro q neighbor p hq;rw[hone] at hq;omega
  · intro hactive
    refine ⟨-1,rfl,?_⟩
    intro neighbor he hne hin
    have hz : neighbor=0 := List.mem_singleton.mp hin
    subst neighbor
    rcases he with he|he <;> exact hloop (1,1) he rfl


theorem nth_mem (xs : List Int) (i : Int) (hi : 0 ≤ i ∧ i < Zlength xs) : Znth i xs 0 ∈ xs := by
  have hin : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length:Int) at hi;omega
  change xs.getD i.toNat 0 ∈ xs
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin]
  exact List.getElem_mem hin

theorem nodup_nth_injective (xs : List Int) (i j : Int) (hn : xs.Nodup)
    (hi : 0 ≤ i ∧ i < Zlength xs) (hj : 0 ≤ j ∧ j < Zlength xs) (he : Znth i xs 0=Znth j xs 0) : i=j := by
  have hin : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length:Int) at hi;omega
  have hjn : j.toNat < xs.length := by change 0 ≤ j ∧ j < (xs.length:Int) at hj;omega
  change xs.getD i.toNat 0=xs.getD j.toNat 0 at he
  rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hin,List.getElem?_eq_getElem hjn] at he
  have heq:=(hn.getElem_inj_iff (hi:=hin) (hj:=hjn)).mp he
  omega

theorem pre_edge_bounds (n k u v : Int) (edges : List Edge) (hp : Pre n k edges)
    (he : (u+1,v+1) ∈ edges ∨ (v+1,u+1) ∈ edges) : (0 ≤ u ∧ u < n) ∧ (0 ≤ v ∧ v < n) := by
  have hb:=Unifysl.coq_list_forall_iff_forall_mem.mp hp.2.2.2.1
  rcases he with he|he
  · have h:=hb _ he;dsimp only[Prod.fst,Prod.snd] at h;omega
  · have h:=hb _ he;dsimp only[Prod.fst,Prod.snd] at h;omega

theorem adjacency_slot_edge (n v s : Int) (edges : List Edge) (heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (hv : 0 ≤ v ∧ v < n) (hs : AdjacencySlot heads next v s) :
    (v+1,Znth s tos 0+1) ∈ edges ∨ (Znth s tos 0+1,v+1) ∈ edges := by
  have hb:=hs.2.1
  rw[ha.2.2.1] at hb
  exact (ha.2.2.2.2.2.2.1 v _ hv (ha.2.2.2.2.2.1 s hb).1).mpr ⟨s,hs,rfl⟩

theorem adjacency_next_tail (next : List Int) (a b : Int) (hp : clos_refl_trans (AdjacencyNext next) a b) (hne : a ≠ b) :
    clos_refl_trans (AdjacencyNext next) (Znth a next (-1)) b := by
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hs,hr⟩
  · exact False.elim (hne he)
  · rw[hs.2] at hr;exact hr

theorem adjacency_next_cons (next : List Int) (a b : Int) (ha : 0 ≤ a ∧ a < Zlength next)
    (hp : clos_refl_trans (AdjacencyNext next) (Znth a next (-1)) b) : clos_refl_trans (AdjacencyNext next) a b :=
  clos_refl_trans_cons ⟨ha,rfl⟩ hp

theorem adjacency_slot_next (heads next : List Int) (v s : Int) (hs : AdjacencySlot heads next v s)
    (hb : 0 ≤ Znth s next (-1) ∧ Znth s next (-1) < Zlength next) :
    AdjacencySlot heads next v (Znth s next (-1)) := ⟨hs.1,hb,clos_refl_trans_snoc hs.2.2 ⟨hs.2.1,rfl⟩⟩

theorem adjacency_reach_le (next : List Int) (a b : Int) (hd : DescendingNext next)
    (hb : 0 ≤ b) (hp : clos_refl_trans (AdjacencyNext next) a b) : b ≤ a := by
  induction hp using clos_refl_trans_induction_1n with
  | hrefl a => omega
  | hstep a m b hs ht ih =>
    have hn:=hd a hs.1
    have he:=hs.2
    have hi:=ih hb
    rcases hn with hn|hn <;> omega

theorem traversal_parent_in_order (n processed v p : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (hs : TraversalState n edges processed order parents) (hactive : processed < Zlength order)
    (hv : v=Znth processed order 0) (hparent : Znth v parents none=some p) (hp : 0 ≤ p) : p ∈ order := by
  obtain ⟨_,ep,hep,hshape⟩:=hs.2.2.2.2.2.1 processed ⟨hs.2.1.1,hactive⟩
  rw[← hv,hparent] at hep
  have he : ep=p := (Option.some.inj hep).symm
  subst ep
  rcases hshape with hroot|⟨pp,hp0,hpp,hpv,he⟩
  · omega
  · rw[hpv];exact nth_mem order pp (by have hproc:=hs.2.1;omega)

theorem traversal_missing_length_lt (n processed fresh : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (hs : TraversalState n edges processed order parents) (hb : 0 ≤ fresh ∧ fresh < n) (hf : fresh ∉ order) : Zlength order < n := by
  have hl:=hs.2.2.1
  by_contra hbad
  have heq : Zlength order=n := by omega
  exact hf (bounded_nodup_complete n order (by omega) heq hs.2.2.2.1 (fun q hq=>(hs.2.2.2.2.2.1 q hq).1) fresh hb)

theorem traversal_finish_entry (n processed v p : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (heads tos next : List Int) (hactive : processed < Zlength order) (hv : v=Znth processed order 0)
    (hs : TraversalAdjState n edges processed order parents heads tos next v p (-1)) :
    TraversalEntryState n edges (processed+1) order parents := by
  have hdone:=hs.2.2.2.2.2.2.2.2.2
  obtain ⟨hl,hproc,hol,hod,hor,hvertices,hclosed,hpending⟩:=hs.1
  constructor
  · refine ⟨hl,by omega,hol,hod,hor,hvertices,?_,?_⟩
    · intro q neighbor hq he
      by_cases hlt : q < processed
      · exact hclosed q neighbor ⟨hq.1,hlt⟩ he
      · have heq : q=processed := by omega
        subst q;rw[← hv] at he;exact hdone rfl neighbor he
    · intro q neighbor p hq hcell he hne
      exact hpending q neighbor p (by omega) hcell he hne
  · intro hnext
    obtain ⟨_,ep,hcell,hshape⟩:=hvertices (processed+1) (by omega)
    exact ⟨ep,hcell,fun neighbor he hne=>hpending (processed+1) neighbor ep (by omega) hcell he hne⟩

theorem connected_prefix_of_traversal (n processed : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (hs : TraversalState n edges processed order parents) : ConnectedDiscoveryPrefix edges order := by
  intro q hq
  obtain ⟨_,p,hcell,hshape⟩:=hs.2.2.2.2.2.1 q (by omega)
  rcases hshape with hroot|⟨pp,hp0,hpq,hpv,he⟩
  · omega
  · exact ⟨pp,hp0,hpq,by rw[← hpv];exact he⟩

theorem traversal_append_state (n processed v fresh : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (hcut : TreeAttachmentCut edges) (hs : TraversalState n edges processed order parents)
    (hactive : processed < Zlength order) (hv : v=Znth processed order 0) (hb : 0 ≤ fresh ∧ fresh < n)
    (hf : fresh ∉ order) (hlt : Zlength order < n) (he : (fresh+1,v+1) ∈ edges ∨ (v+1,fresh+1) ∈ edges) :
    TraversalState n edges processed (order++[fresh]) (replace_Znth fresh (some v) parents) := by
  have hconn:=connected_prefix_of_traversal n processed edges order parents hs
  obtain ⟨hl,hproc,hol,hod,hor,hvertices,hclosed,hpending⟩:=hs
  have hv_mem : v ∈ order := by rw[hv];exact nth_mem order processed ⟨hproc.1,hactive⟩
  have hnewlen : Zlength (order++[fresh])=Zlength order+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];omega
  have hneq : ∀ q,0 ≤ q ∧ q < Zlength order → fresh ≠ Znth q order 0 := by
    intro q hq heq;exact hf (heq ▸ nth_mem order q hq)
  refine ⟨by rw[Zlength_replace_Znth];exact hl,by rw[hnewlen];omega,by rw[hnewlen];omega,?_,?_,?_,?_,?_⟩
  · apply List.nodup_append.mpr
    exact ⟨hod,List.nodup_singleton fresh,fun x hx y hy heq=>hf ((List.mem_singleton.mp hy ▸ heq) ▸ hx)⟩
  · rw[nth_app_left order [fresh] 0 0 (by omega)];exact hor
  · intro q hq
    dsimp only
    rw[hnewlen] at hq
    by_cases hqold : q < Zlength order
    · rw[nth_app_left order [fresh] q 0 ⟨hq.1,hqold⟩]
      obtain ⟨hy,ep,hcell,hshape⟩:=hvertices q ⟨hq.1,hqold⟩
      refine ⟨hy,ep,?_,?_⟩
      · rw[Znth_replace_Znth_Diff none parents fresh (Znth q order 0) (some v) (by rw[hl];exact hb) (by rw[hl];exact hy) (hneq q ⟨hq.1,hqold⟩)]
        exact hcell
      · rcases hshape with hroot|⟨pp,hp0,hpp,hpv,he⟩
        · exact Or.inl hroot
        · exact Or.inr ⟨pp,hp0,hpp,by rw[nth_app_left order [fresh] pp 0 (by omega)];exact hpv,he⟩
    · have heq : q=Zlength order := by omega
      rw[heq,nth_snoc]
      exact ⟨hb,v,by rw[Znth_replace_Znth_Same none parents fresh (some v) (by rw[hl];exact hb)],
        Or.inr ⟨processed,hproc.1,hactive,by rw[nth_app_left order [fresh] processed 0 ⟨hproc.1,hactive⟩];exact hv,he⟩⟩
  · intro q neighbor hq he
    rw[nth_app_left order [fresh] q 0 (by omega)] at he
    exact List.mem_append_left _ (hclosed q neighbor hq he)
  · intro q neighbor ep hq hcell hedge hne hin
    rw[hnewlen] at hq
    by_cases hqold : q < Zlength order
    · have hqb : 0 ≤ q ∧ q < Zlength order := by omega
      have hy:=(hvertices q hqb).1
      rw[nth_app_left order [fresh] q 0 hqb] at hcell hedge
      rw[Znth_replace_Znth_Diff none parents fresh (Znth q order 0) (some v) (by rw[hl];exact hb) (by rw[hl];exact hy) (hneq q hqb)] at hcell
      rcases List.mem_append.mp hin with hin|hin
      · exact hpending q neighbor ep ⟨hq.1,hqold⟩ hcell hedge hne hin
      · have hnf : neighbor=fresh := List.mem_singleton.mp hin
        subst neighbor
        have hqv : Znth q order 0 ≠ v := by
          intro heq
          rw[hv] at heq
          have hi:=nodup_nth_injective order q processed hod hqb ⟨hproc.1,hactive⟩ heq
          omega
        exact hcut order fresh v (Znth q order 0) hod hconn hf hv_mem he (Or.symm hedge) hqv (List.mem_append_left _ (nth_mem order q hqb))
    · have heq : q=Zlength order := by omega
      rw[heq,nth_snoc] at hcell hedge
      rw[Znth_replace_Znth_Same none parents fresh (some v) (by rw[hl];exact hb)] at hcell
      have hpv : ep=v := (Option.some.inj hcell).symm
      subst ep
      exact hcut order fresh v neighbor hod hconn hf hv_mem he hedge hne hin

theorem adjacency_no_path_minus (next : List Int) (s : Int) (hb : 0 ≤ s)
    (hp : clos_refl_trans (AdjacencyNext next) (-1) s) : False := by
  rcases clos_refl_trans_cases Int (AdjacencyNext next) hp with he|⟨m,hs,hr⟩
  · omega
  · have h:=hs.1;omega

theorem traversal_advance_common (n k processed v p cursor : Int) (edges : List Edge)
    (oldOrder order : List Int) (oldParents parents : List (Option Int)) (heads tos next : List Int)
    (hp : Pre n k edges) (ha : AdjacencyModel n edges heads tos next)
    (hs : TraversalAdjState n edges processed oldOrder oldParents heads tos next v p cursor)
    (hc : cursor ≠ -1) (htr : TraversalState n edges processed order parents)
    (hparent : Znth v parents none=some p) (hsub : oldOrder ⊆ order) (hcurrent : Znth cursor tos 0 ∈ order)
    (hfresh : ∀ s,AdjacencySlot heads next v s → clos_refl_trans (AdjacencyNext next) (Znth cursor next (-1)) s →
      Znth s tos 0 ≠ p → Znth s tos 0 ∉ order) :
    TraversalAdjState n edges processed order parents heads tos next v p (Znth cursor next (-1)) := by
  obtain ⟨htrav,hcb,hvb,hpar,hslot,hscanned,hfreshold,htarget,hcurfresh,hdone⟩:=hs
  have hcs : AdjacencySlot heads next v cursor := hslot.resolve_left hc
  have hnextshape:=(ha.2.2.2.2.2.1 cursor (by have hb:=hcs.2.1;rw[ha.2.2.1] at hb;exact hb)).2
  have hnb : -1 ≤ Znth cursor next (-1) ∧ Znth cursor next (-1) < 2*n-2 := by rcases hnextshape with h|h <;> omega
  have hnextslot : Znth cursor next (-1) ≠ -1 → AdjacencySlot heads next v (Znth cursor next (-1)) := by
    intro hne
    apply adjacency_slot_next heads next v cursor hcs
    rw[ha.2.2.1];omega
  have htargetnew : Znth cursor next (-1) ≠ -1 → 0 ≤ Znth (Znth cursor next (-1)) tos 0 ∧ Znth (Znth cursor next (-1)) tos 0 < n := by
    intro hne;exact (ha.2.2.2.2.2.1 _ (by omega)).1
  have hscannednew : ∀ s,AdjacencySlot heads next v s →
      (Znth cursor next (-1)= -1 ∨ ¬clos_refl_trans (AdjacencyNext next) (Znth cursor next (-1)) s) → Znth s tos 0 ∈ order := by
    intro s hslot hbefore
    by_cases heq : s=cursor
    · rw[heq];exact hcurrent
    · apply hsub
      apply hscanned s hslot
      right
      intro hreach
      have ht:=adjacency_next_tail next cursor s hreach (Ne.symm heq)
      rcases hbefore with hterm|hnot
      · rw[hterm] at ht;exact adjacency_no_path_minus next s hslot.2.1.1 ht
      · exact hnot ht
  refine ⟨htr,hnb,hvb,hparent,?_,hscannednew,hfresh,htargetnew,?_,?_⟩
  · by_cases heq : Znth cursor next (-1)= -1
    · exact Or.inl heq
    · exact Or.inr (hnextslot heq)
  · intro hne hnp
    have hf:=hfresh _ (hnextslot hne) ⟨0,rfl⟩ hnp
    exact ⟨hf,traversal_missing_length_lt n processed _ edges order parents htr (htargetnew hne) hf⟩
  · intro hterm neighbor hedge
    have hnb:=(pre_edge_bounds n k v neighbor edges hp hedge).2
    obtain ⟨s,hslot,he⟩:=(ha.2.2.2.2.2.2.1 v neighbor hvb hnb).mp hedge
    rw[← he]
    exact hscannednew s hslot (Or.inl hterm)

theorem traversal_advance_parent (n k processed v p cursor : Int) (edges : List Edge)
    (order : List Int) (parents : List (Option Int)) (heads tos next : List Int)
    (hp : Pre n k edges) (ha : AdjacencyModel n edges heads tos next)
    (hactive : processed < Zlength order) (hv : v=Znth processed order 0) (hc : cursor ≠ -1)
    (hto : Znth cursor tos 0=p) (hs : TraversalAdjState n edges processed order parents heads tos next v p cursor) :
    TraversalAdjState n edges processed order parents heads tos next v p (Znth cursor next (-1)) := by
  have hpb : 0 ≤ p := by have hb:=hs.2.2.2.2.2.2.2.1 hc;rw[hto] at hb;exact hb.1
  have hpin:=traversal_parent_in_order n processed v p edges order parents hs.1 hactive hv hs.2.2.2.1 hpb
  apply traversal_advance_common n k processed v p cursor edges order order parents parents heads tos next hp ha hs hc hs.1 hs.2.2.2.1 (fun _ h=>h) (by rw[hto];exact hpin)
  intro s hslot hreach hne
  apply hs.2.2.2.2.2.2.1 s hslot
  · apply adjacency_next_cons next cursor s
    · have hcs:=hs.2.2.2.2.1.resolve_left hc;exact hcs.2.1
    · exact hreach
  · exact hne

theorem traversal_append_advance (n k processed v p cursor : Int) (edges : List Edge)
    (order : List Int) (parents : List (Option Int)) (heads tos next : List Int)
    (hp : Pre n k edges) (hcut : TreeAttachmentCut edges) (ha : AdjacencyModel n edges heads tos next)
    (hactive : processed < Zlength order) (hv : v=Znth processed order 0) (hc : cursor ≠ -1)
    (hto : Znth cursor tos 0 ≠ p) (hs : TraversalAdjState n edges processed order parents heads tos next v p cursor) :
    TraversalAdjState n edges processed (order++[Znth cursor tos 0]) (replace_Znth (Znth cursor tos 0) (some v) parents)
      heads tos next v p (Znth cursor next (-1)) := by
  have hcs:=hs.2.2.2.2.1.resolve_left hc
  have hf:=hs.2.2.2.2.2.2.2.2.1 hc hto
  have hb:=hs.2.2.2.2.2.2.2.1 hc
  have he:=adjacency_slot_edge n v cursor edges heads tos next ha hs.2.2.1 hcs
  have htr:=traversal_append_state n processed v (Znth cursor tos 0) edges order parents hcut hs.1 hactive hv hb hf.1 hf.2 (Or.symm he)
  have hneq : Znth cursor tos 0 ≠ v := by
    intro heq;apply hf.1;rw[heq,hv];exact nth_mem order processed ⟨hs.1.2.1.1,hactive⟩
  have hparent : Znth v (replace_Znth (Znth cursor tos 0) (some v) parents) none=some p := by
    rw[Znth_replace_Znth_Diff none parents (Znth cursor tos 0) v (some v) (by rw[hs.1.1];exact hb) (by rw[hs.1.1];exact hs.2.2.1) hneq]
    exact hs.2.2.2.1
  apply traversal_advance_common n k processed v p cursor edges order (order++[Znth cursor tos 0]) parents (replace_Znth (Znth cursor tos 0) (some v) parents) heads tos next hp ha hs hc htr hparent
    (fun _ h=>List.mem_append_left _ h) (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  intro s hslot hreach hnp hin
  have hold:=hs.2.2.2.2.2.2.1 s hslot (adjacency_next_cons next cursor s hcs.2.1 hreach) hnp
  rcases List.mem_append.mp hin with hin|hin
  · exact hold hin
  · have heq:=List.mem_singleton.mp hin
    have hsc : s=cursor := ha.2.2.2.2.2.2.2 v s cursor hslot hcs heq
    have hd : DescendingNext next := by
      intro q hq;rw[ha.2.2.1] at hq;exact (ha.2.2.2.2.2.1 q hq).2
    have hle:=adjacency_reach_le next (Znth cursor next (-1)) s hd hslot.2.1.1 hreach
    have hdown:=hd cursor hcs.2.1
    have hc0:=hcs.2.1.1
    rcases hdown with h|h <;> omega

theorem reachable_closed (edges : List Edge) (seen : List Int) (x y : Int) (hx : x-1 ∈ seen)
    (hc : ∀ a b,a-1 ∈ seen → EdgePresent edges (fun _=>False) a b → b-1 ∈ seen)
    (hp : ConnectedWithout edges (fun _=>False) x y) : y-1 ∈ seen := by
  induction hp using clos_refl_trans_induction_1n with
  | hrefl a => exact hx
  | hstep a m b hs ht ih => exact ih (hc a m hx hs)

theorem nth_some (xs : List Int) (i d : Int) (hi : 0 ≤ i ∧ i < Zlength xs) :
    Znth i (xs.map some) none=some (Znth i xs d) := by
  have hin : i.toNat < xs.length := by change 0 ≤ i ∧ i < (xs.length:Int) at hi;omega
  change (xs.map some).getD i.toNat none=some (xs.getD i.toNat d)
  rw[List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hin]
  rfl

theorem options_all_some (cells : List (Option Int))
    (ha : ∀ i,0 ≤ i ∧ i < Zlength cells → ∃ v,Znth i cells none=some v) : ∃ xs : List Int,cells=xs.map some := by
  induction cells with
  | nil => exact ⟨[],rfl⟩
  | cons c cs ih =>
    have hlen : Zlength (c::cs)=Zlength cs+1 := by rw[Zlength_cons]
    obtain ⟨v,hv⟩:=ha 0 (by rw[hlen];have h:=Zlength_nonneg cs;omega)
    change c=some v at hv
    obtain ⟨xs,hxs⟩:=ih (by
      intro i hi
      obtain ⟨w,hw⟩:=ha (i+1) (by rw[hlen];omega)
      rw[Znth_cons none (i+1) c cs (by omega),show i+1-1=i by omega] at hw
      exact ⟨w,hw⟩)
    exact ⟨v::xs,by rw[hv,hxs];rfl⟩

theorem traversal_complete_rooted_order (n k processed : Int) (edges : List Edge) (order : List Int)
    (cells : List (Option Int)) (hp : Pre n k edges) (hprocessed : processed=Zlength order)
    (hs : TraversalState n edges processed order cells) :
    ∃ parents,Zlength order=n ∧ cells=parents.map some ∧ RootedOrderModel n edges parents order ∧
      ∀ j,0 ≤ j ∧ j < n → ((0 ≤ Znth j order 0 ∧ Znth j order 0 < n) ∧ -1 ≤ Znth j parents 0) ∧ Znth j parents 0 < n := by
  have hkn:=hp.1
  have hconnected:=hp.2.2.2.2.2.2.2.1
  obtain ⟨hl,hproc,hol,hod,hor,hvertices,hclosed,hpending⟩:=hs
  have hseen : ∀ v,0 ≤ v ∧ v < n → v ∈ order := by
    intro v hv
    have hstart : 1-1 ∈ order := by change 0 ∈ order;rw[← hor];exact nth_mem order 0 (by omega)
    have hclose : ∀ a b,a-1 ∈ order → EdgePresent edges (fun _=>False) a b → b-1 ∈ order := by
      intro a b ha he
      obtain ⟨q,hq0,hql,hqa⟩:=member_nth order (a-1) ha
      apply hclosed q (b-1) (by omega)
      rw[hqa,show a-1+1=a by omega,show b-1+1=b by omega]
      exact he.1
    have h:=reachable_closed edges order 1 (v+1) hstart hclose (hconnected (v+1) (by omega))
    simpa only[Int.add_sub_cancel] using h
  have hlen : Zlength order=n := by
    have hr : ((List.range n.toNat).map Int.ofNat) ⊆ order := by
      intro v hv
      obtain ⟨i,hi,he⟩:=List.mem_map.mp hv
      have hi':=List.mem_range.mp hi
      apply hseen v
      rw[← he];simp only[Int.ofNat_eq_coe];omega
    have hnd : ((List.range n.toNat).map Int.ofNat).Nodup := List.nodup_range.map (by intro a b h;simp only[Int.ofNat_eq_coe] at h;omega)
    have hle:=(List.subperm_of_subset hnd hr).length_le
    simp only[List.length_map,List.length_range] at hle
    change 1 ≤ (order.length:Int) ∧ (order.length:Int) ≤ n at hol
    change (order.length:Int)=n
    omega
  have hperm:=bounded_nodup_perm n order (by omega) hlen hod (fun q hq=>(hvertices q hq).1)
  have hall : ∀ i,0 ≤ i ∧ i < Zlength cells → ∃ p,Znth i cells none=some p := by
    intro i hi
    obtain ⟨q,hq0,hql,hqi⟩:=member_nth order i (hseen i (by omega))
    obtain ⟨_,p,hcell,hshape⟩:=hvertices q ⟨hq0,hql⟩
    rw[hqi] at hcell
    exact ⟨p,hcell⟩
  obtain ⟨parents,hcells⟩:=options_all_some cells hall
  have hpl : Zlength parents=n := by rw[hcells] at hl;simp only[Zlength,List.length_map] at hl;exact hl
  have hroot : Znth 0 parents (-1)= -1 := by
    obtain ⟨_,p,hcell,hshape⟩:=hvertices 0 (by omega)
    rw[hcells,hor,nth_some parents 0 (-1) (by rw[hpl];omega)] at hcell
    have he:=Option.some.inj hcell
    rcases hshape with hr|⟨pp,hp0,hpp,_⟩ <;> omega
  have hparents : ∀ q,1 ≤ q ∧ q < n → ∃ pp,0 ≤ pp ∧ pp < q ∧
      Znth (Znth q order 0) parents (-1)=Znth pp order 0 ∧
      ((Znth q order 0+1,Znth pp order 0+1) ∈ edges ∨ (Znth pp order 0+1,Znth q order 0+1) ∈ edges) := by
    intro q hq
    obtain ⟨hv,p,hcell,hshape⟩:=hvertices q (by omega)
    rcases hshape with hr|⟨pp,hp0,hpp,hpv,he⟩
    · omega
    · rw[hcells,nth_some parents _ (-1) (by rw[hpl];exact hv)] at hcell
      have hparent:=Option.some.inj hcell
      exact ⟨pp,hp0,hpp,hparent.trans hpv,by rw[← hpv];exact he⟩
  refine ⟨parents,hlen,hcells,⟨by omega,hpl,hlen,hperm,hor,hroot,hparents⟩,?_⟩
  intro j hj
  have hob:=(hvertices j (by omega)).1
  obtain ⟨q,hq0,hql,hqj⟩:=member_nth order j (hseen j hj)
  obtain ⟨_,p,hcell,hshape⟩:=hvertices q ⟨hq0,hql⟩
  rw[hcells,hqj,nth_some parents j 0 (by rw[hpl];exact hj)] at hcell
  have he:=Option.some.inj hcell
  have hpb : -1 ≤ p ∧ p < n := by
    rcases hshape with hr|⟨pp,hp0,hpp,hpv,hedge⟩
    · omega
    · have hb:=(hvertices pp (by omega)).1
      omega
  exact ⟨⟨hob,by omega⟩,by omega⟩

theorem cut_advance (n k minimum cursor components nc : Int) (edges : List Edge)
    (parents order sizes cs ns : List Int) (hc : 0 ≤ cursor)
    (hs : CutScanState n k edges minimum cursor components parents order sizes)
    (hcut : (Znth (Znth cursor order 0) sizes 0 ≥ minimum ∧ nc=components+1 ∧ cs=replace_Znth (Znth cursor order 0) 0 sizes) ∨
      (Znth (Znth cursor order 0) sizes 0 < minimum ∧ nc=components ∧ cs=sizes))
    (hprop : (Znth (Znth cursor order 0) parents (-1) ≥ 0 ∧ ns=replace_Znth (Znth (Znth cursor order 0) parents (-1))
      (Znth (Znth (Znth cursor order 0) parents (-1)) cs 0+Znth (Znth cursor order 0) cs 0) cs) ∨
      (Znth (Znth cursor order 0) parents (-1) < 0 ∧ ns=cs)) :
    CutScanState n k edges minimum (cursor-1) nc parents order ns := by
  obtain ⟨hcb,hcount,hpl,hol,hr,hnb,fc,fs,hscan,hfc,hfl,hfb,hth⟩:=hs
  cases hscan with
  | done _ _ _ => omega
  | @step cursor components sizes nc' ns' fc fs hcursor hb hstep htail =>
    obtain ⟨cs',hcut',hprop',hnextb⟩:=hstep
    have hsame : nc'=nc ∧ cs'=cs := by
      rcases hcut' with ⟨h,e,r⟩|⟨h,e,r⟩ <;> rcases hcut with ⟨h',e',r'⟩|⟨h',e',r'⟩
      · exact ⟨by omega,r.trans r'.symm⟩
      · omega
      · omega
      · exact ⟨by omega,r.trans r'.symm⟩
    rcases hsame with ⟨rfl,rfl⟩
    have heq : ns'=ns := by
      rcases hprop' with ⟨h,r⟩|⟨h,r⟩ <;> rcases hprop with ⟨h',r'⟩|⟨h',r'⟩
      · exact r.trans r'.symm
      · omega
      · omega
      · exact r.trans r'.symm
    subst ns
    have hnc : nc'=components+1 ∨ nc'=components := by rcases hcut with h|h;exact Or.inl h.2.1;exact Or.inr h.2.1
    exact ⟨by omega,by rcases hnc with h|h <;> omega,hpl,hol,hr,hnextb,fc,fs,htail,hfc,hfl,hfb,hth⟩

theorem search_feasible (n k lo hi best mid : Int) (edges : List Edge)
    (hs : SearchState n k edges lo hi best) (hm : lo ≤ mid ∧ mid ≤ hi)
    (hf : ThresholdFeasible n k edges mid) : SearchState n k edges (mid+1) hi mid := by
  obtain ⟨hl,hh,hb,opt,hspec,ho,hbest,hinterval⟩:=hs
  obtain ⟨opt',hspec',hmid⟩:=hf
  have heq:=spec_unique n k edges opt' opt hspec' hspec
  refine ⟨by omega,hh,by omega,opt,hspec,ho,by omega,?_⟩
  rcases hinterval with h|h
  · by_cases heq : mid=opt
    · exact Or.inr ⟨heq,by omega⟩
    · exact Or.inl ⟨by omega,h.2⟩
  · omega

theorem search_infeasible (n k lo hi best mid : Int) (edges : List Edge)
    (hs : SearchState n k edges lo hi best) (hm : lo ≤ mid ∧ mid ≤ hi)
    (hf : ¬ThresholdFeasible n k edges mid) : SearchState n k edges lo (mid-1) best := by
  obtain ⟨hl,hh,hb,opt,hspec,ho,hbest,hinterval⟩:=hs
  have hlt : opt < mid := by by_contra h;exact hf ⟨opt,hspec,by omega⟩
  refine ⟨hl,by omega,hb,opt,hspec,ho,hbest,?_⟩
  rcases hinterval with h|h
  · exact Or.inl ⟨h.1,by omega⟩
  · exact Or.inr h

theorem traversal_vertex_bounds (n processed : Int) (edges : List Edge) (order : List Int) (parents : List (Option Int))
    (hs : TraversalState n edges processed order parents) (q : Int) (hq : 0 ≤ q ∧ q < Zlength order) :
    (0 ≤ Znth q order 0 ∧ Znth q order 0 < n) ∧ ∃ p,(Znth (Znth q order 0) parents none=some p ∧ -1 ≤ p) ∧ p < n := by
  obtain ⟨hv,p,hcell,hshape⟩:=hs.2.2.2.2.2.1 q hq
  refine ⟨hv,p,⟨hcell,?_⟩,?_⟩ <;>
    rcases hshape with hr|⟨pp,hp0,hpq,hpv,he⟩
  · omega
  · have hb:=(hs.2.2.2.2.2.1 pp (by omega)).1;omega
  · have hn:=hs.2.2.1;omega
  · have hb:=(hs.2.2.2.2.2.1 pp (by omega)).1;omega

theorem adjacency_bounds (n : Int) (edges : List Edge) (heads tos next : List Int)
    (ha : AdjacencyModel n edges heads tos next) (q : Int) (hq : 0 ≤ q ∧ q < 2*n-2) :
    ((0 ≤ Znth q tos 0 ∧ Znth q tos 0 < n) ∧ -1 ≤ Znth q next 0) ∧ Znth q next 0 < 2*n-2 := by
  have hb:=ha.2.2.2.2.2.1 q hq
  have hd:=Znth_indep next q (-1) 0 (by rw[ha.2.2.1];exact hq)
  rcases hb.2 with h|h <;> exact ⟨⟨hb.1,by omega⟩,by omega⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P049_1946C_tree_cutting_lib
