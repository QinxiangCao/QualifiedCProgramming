import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def NonemptyWallColumn (grid : List (List Int)) (col : Int) : Prop := ∃ row, (0≤row ∧ row<Zlength grid) ∧ Znth col (Znth row grid []) 0=66
def StartsWallSegment (grid : List (List Int)) (col : Int) : Prop :=
  (0≤col ∧ col<Zlength (Znth 0 grid [])) ∧ NonemptyWallColumn grid col ∧ (col=0 ∨ ¬NonemptyWallColumn grid (col-1))
def Pre (r c : Int) (grid : List (List Int)) : Prop :=
  (1≤r ∧ r≤100) ∧ (1≤c ∧ c≤100) ∧ Zlength grid=r ∧ Forall (fun row=>Zlength row=c ∧ Forall (fun cell=>cell=66 ∨ cell=46) row) grid
noncomputable def Spec (_r _c : Int) (grid : List (List Int)) (out : Int) : Prop :=
  out=SumLib.sum (fun col : Int=>(0≤col ∧ col<Zlength (Znth 0 grid [])) ∧ StartsWallSegment grid col) (fun _=>1)
def NonemptyWallColumnBefore (grid : List (List Int)) (rows col : Int) : Prop := ∃ row,(0≤row ∧ row<rows) ∧ Znth col (Znth row grid []) 0=66
def OccupancyValue (occupied : Int) (present : Prop) : Prop := (occupied=1 ∧ present) ∨ (occupied=0 ∧ ¬present)
def WallColumnsAfterRows (grid : List (List Int)) (rows : Int) (occupied : List Int) : Prop :=
  Zlength occupied=100 ∧ ∀ col,0≤col ∧ col<100 → OccupancyValue (Znth col occupied 0) (NonemptyWallColumnBefore grid rows col)
def WallColumnsDuringRow (grid : List (List Int)) (row next_col : Int) (occupied : List Int) : Prop :=
  Zlength occupied=100 ∧ ∀ col,0≤col ∧ col<100 → OccupancyValue (Znth col occupied 0)
    ((col<next_col ∧ NonemptyWallColumnBefore grid (row+1) col) ∨ (next_col≤col ∧ NonemptyWallColumnBefore grid row col))
noncomputable def SegmentCountPrefix (grid : List (List Int)) (next_col segments : Int) : Prop :=
  segments=SumLib.sum (fun col : Int=>(0≤col ∧ col<next_col) ∧ StartsWallSegment grid col) (fun _=>1)

theorem occupancy_congr (v : Int) (P Q : Prop) (he : P↔Q) (hv : OccupancyValue v P) : OccupancyValue v Q := by
  rcases hv with ⟨h,hp⟩|⟨h,hp⟩
  · exact Or.inl ⟨h,he.mp hp⟩
  · exact Or.inr ⟨h,fun hq=>hp (he.mpr hq)⟩
theorem row_start (grid : List (List Int)) (row : Int) (occupied : List Int)
    (h : WallColumnsAfterRows grid row occupied) : WallColumnsDuringRow grid row 0 occupied := by
  refine ⟨h.1,?_⟩
  intro col hc
  apply occupancy_congr _ _ _ _ (h.2 col hc)
  constructor
  · intro hp;exact Or.inr ⟨hc.1,hp⟩
  · rintro (⟨hlt,hp⟩|⟨hle,hp⟩)
    · omega
    · exact hp

theorem row_complete (r c : Int) (grid : List (List Int)) (row : Int) (occupied : List Int)
    (hp : Pre r c grid) (hr : 0≤row ∧ row<r) (h : WallColumnsDuringRow grid row c occupied) :
    WallColumnsAfterRows grid (row+1) occupied := by
  have hshape := ((Forall_Znth _ [] grid).mp hp.2.2.2 row (by rw [hp.2.2.1];exact hr)).1
  refine ⟨h.1,?_⟩
  intro col hc
  apply occupancy_congr _ _ _ _ (h.2 col hc)
  constructor
  · rintro (⟨hlt,hp⟩|⟨hle,w,hw,hcell⟩)
    · exact hp
    · exact ⟨w,by omega,hcell⟩
  · intro hpresent
    by_cases hcol : col<c
    · exact Or.inl ⟨hcol,hpresent⟩
    · right
      refine ⟨by omega,?_⟩
      obtain ⟨w,hw,hcell⟩ := hpresent
      refine ⟨w,⟨hw.1,?_⟩,hcell⟩
      by_contra hnot
      have he : w=row := by omega
      rw [he] at hcell
      have hover : Znth col (Znth row grid []) 0=0 := by
        have hlen : (Znth row grid []).length≤col.toNat := by
          change ((Znth row grid []).length:Int)=c at hshape
          omega
        change ((Znth row grid [])[col.toNat]?.getD 0)=0
        rw [List.getElem?_eq_none hlen]
        rfl
      omega

theorem pre_from_rows (r c : Int) (grid : List (List Int)) (d : List Int)
    (hr : 1≤r ∧ r≤100) (hc : 1≤c ∧ c≤100) (hl : Zlength grid=r)
    (hrows : ∀ row,0≤row ∧ row<r → Zlength (Znth row grid d)=c)
    (hcells : ∀ row col,((0≤row ∧ row<r) ∧ 0≤col) ∧ col<c → Znth col (Znth row grid []) 0=66 ∨ Znth col (Znth row grid []) 0=46) : Pre r c grid := by
  refine ⟨hr,hc,hl,?_⟩
  apply (Forall_Znth _ [] grid).mpr
  intro row hrow
  have hrange : 0≤row ∧ row<r := by omega
  have hlen : Zlength (Znth row grid [])=c := by rw [Znth_indep grid row [] d hrow];exact hrows row hrange
  refine ⟨hlen,?_⟩
  apply (Forall_Znth _ 0 _).mpr
  intro col hcol
  exact hcells row col (by omega)

theorem mark_current (grid : List (List Int)) (row j : Int) (occupied : List Int)
    (hr : 0≤row) (hj : 0≤j ∧ j<100) (hcell : Znth j (Znth row grid []) 0=66)
    (hs : WallColumnsDuringRow grid row j occupied) : WallColumnsDuringRow grid row (j+1) (replace_Znth j 1 occupied) := by
  refine ⟨by rw [Zlength_replace_Znth];exact hs.1,?_⟩
  intro col hc
  by_cases he : col=j
  · subst col
    rw [Znth_replace_Znth_Same 0 _ _ _ (by rw [hs.1];exact hj)]
    exact Or.inl ⟨rfl,Or.inl ⟨by omega,⟨row,by omega,hcell⟩⟩⟩
  · rw [Znth_replace_Znth_Diff 0 _ j col _ (by rw [hs.1];exact hj) (by rw [hs.1];exact hc) (Ne.symm he)]
    apply occupancy_congr _ _ _ _ (hs.2 col hc)
    constructor <;> rintro (⟨hlt,hp⟩|⟨hle,hp⟩)
    · exact Or.inl ⟨by omega,hp⟩
    · exact Or.inr ⟨by omega,hp⟩
    · exact Or.inl ⟨by omega,hp⟩
    · exact Or.inr ⟨by omega,hp⟩

theorem skip_current (grid : List (List Int)) (row j : Int) (occupied : List Int)
    (hj : 0≤j ∧ j<100) (hcell : Znth j (Znth row grid []) 0≠66)
    (hs : WallColumnsDuringRow grid row j occupied) : WallColumnsDuringRow grid row (j+1) occupied := by
  refine ⟨hs.1,?_⟩
  intro col hc
  apply occupancy_congr _ _ _ _ (hs.2 col hc)
  constructor
  · rintro (⟨hlt,hp⟩|⟨hle,hp⟩)
    · exact Or.inl ⟨by omega,hp⟩
    · by_cases he : col=j
      · subst col
        obtain ⟨w,hw,hcell⟩ := hp
        exact Or.inl ⟨by omega,⟨w,by omega,hcell⟩⟩
      · exact Or.inr ⟨by omega,hp⟩
  · rintro (⟨hlt,hp⟩|⟨hle,hp⟩)
    · by_cases he : col=j
      · subst col
        obtain ⟨w,hw,hc⟩ := hp
        have hwr : w<row := by
          by_contra hnot
          have he : w=row := by omega
          rw [he] at hc
          exact hcell hc
        exact Or.inr ⟨by omega,⟨w,by omega,hc⟩⟩
      · exact Or.inl ⟨by omega,hp⟩
    · exact Or.inr ⟨by omega,hp⟩

theorem occupancy_reflect (occupied : Int) (present : Prop) (hv : OccupancyValue occupied present) :
    (occupied=0 ↔ ¬present) ∧ (occupied≠0 → present) := by
  rcases hv with ⟨h,hp⟩|⟨h,hp⟩
  · exact ⟨⟨fun hz=>by omega,fun hn=>False.elim (hn hp)⟩,fun _=>hp⟩
  · exact ⟨⟨fun _=>hp,fun _=>h⟩,fun hn=>False.elim (hn h)⟩
theorem count_as_sum (low high : Int) (P : Int → Prop) :
    SumLib.sum (fun i => (low≤i ∧ i<high) ∧ P i) (fun _ => 1) =
    SumLib.sum (fun i => low≤i ∧ i<high) (fun i => if P i then 1 else 0) := by
  classical
  simp only [SumLib.sum,SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  generalize SumLib.Zrange low high=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]


theorem segment_count_zero (grid : List (List Int)) : SegmentCountPrefix grid 0 0 := by
  unfold SegmentCountPrefix
  rw [count_as_sum,SumLib.sum_Z_range_empty 0 0 _ (by omega)]

theorem segment_count_add (grid : List (List Int)) (j segments : Int)
    (hj : 0≤j) (hs : StartsWallSegment grid j) (hp : SegmentCountPrefix grid j segments) :
    SegmentCountPrefix grid (j+1) (segments+1) := by
  unfold SegmentCountPrefix at *
  rw [count_as_sum] at hp ⊢
  rw [SumLib.sum_Z_range_extend_right 0 j _ hj,if_pos hs,←hp]

theorem segment_count_skip (grid : List (List Int)) (j segments : Int)
    (hj : 0≤j) (hs : ¬StartsWallSegment grid j) (hp : SegmentCountPrefix grid j segments) :
    SegmentCountPrefix grid (j+1) segments := by
  unfold SegmentCountPrefix at *
  rw [count_as_sum] at hp ⊢
  rw [SumLib.sum_Z_range_extend_right 0 j _ hj,if_neg hs,Int.add_zero]
  exact hp

theorem first_row_length (r c : Int) (grid : List (List Int)) (hp : Pre r c grid) : Zlength (Znth 0 grid [])=c := by
  exact ((Forall_Znth _ [] grid).mp hp.2.2.2 0 (by rw [hp.2.2.1];have:=hp.1;omega)).1

theorem segment_count_spec (r c : Int) (grid : List (List Int)) (segments : Int)
    (hp : Pre r c grid) (hs : SegmentCountPrefix grid c segments) : Spec r c grid segments := by
  unfold Spec
  rw [first_row_length r c grid hp]
  exact hs

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P029_690D1_the_wall_easy_lib
