import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
import SumLib.ZRect
import AUXLib.ListLib.Arithmetic
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib
open AUXLib MaxMinLib
namespace KP
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib (card_indicator)
end KP
namespace MA
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib (sorted_unique sorted_tail sorted_head_le)
end MA
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
noncomputable def Card (lo hi : Int) (P : Int → Prop) : Int := SumLib.sum (fun j:Int=>(lo≤j ∧ j<hi) ∧ P j) (fun _=>1)
def QueryReplyTotal (arr : List Int) (queries : List (Int×Int)) : Int := AUXLib.sum (queries.map (fun q=>AUXLib.sum (sublist q.1 (q.2+1) arr)))
def Pre (a : List Int) (queries : List (Int×Int)) : Prop := (1≤Zlength a ∧ Zlength a≤200000) ∧ (1≤Zlength queries ∧ Zlength queries≤200000) ∧ Forall (fun x=>1≤x ∧ x≤200000) a ∧ Forall (fun q=> (0≤q.1 ∧ q.1≤q.2) ∧ q.2<Zlength a) queries
def Spec (a : List Int) (queries : List (Int×Int)) (out : Int) : Prop := max_value_of_subset (·≤·) (fun arranged=>a.Perm arranged) (fun arranged=>QueryReplyTotal arranged queries) out
noncomputable def QueryCoverage (queries : List (Int×Int)) (p : Int) : Int := Card 0 (Zlength queries) (fun j=>(Znth j queries (0,0)).1≤p ∧ p≤(Znth j queries (0,0)).2)
noncomputable def DifferenceValue (queries : List (Int×Int)) (done idx : Int) : Int := Card 0 done (fun j=>(Znth j queries (0,0)).1=idx)-Card 0 done (fun j=>(Znth j queries (0,0)).2+1=idx)
noncomputable def DifferencePrefix (queries : List (Int×Int)) (n done : Int) (diff : List Int) : Prop := Zlength diff=n+1 ∧ (0≤done ∧ done≤Zlength queries) ∧ ∀ k,0≤k ∧ k≤n → Znth k diff 0=DifferenceValue queries done k
noncomputable def CoveragePrefixState (queries : List (Int×Int)) (n done : Int) (diff : List Int) : Prop := Zlength diff=n+1 ∧ (1≤done ∧ done≤n) ∧ (∀ k,0≤k ∧ k<done → Znth k diff 0=QueryCoverage queries k) ∧ (∀ k,done≤k ∧ k≤n → Znth k diff 0=DifferenceValue queries (Zlength queries) k)
noncomputable def CoverageProfile (queries : List (Int×Int)) (n : Int) (coverage : List Int) : Prop := Zlength coverage=n ∧ ∀ k,0≤k ∧ k<n → Znth k coverage 0=QueryCoverage queries k
def DotProduct (xs ys : List Int) : Int := AUXLib.sum ((xs.zip ys).map (fun p=>p.1*p.2))
def DotProductPrefix (xs ys : List Int) (done total : Int) : Prop := (0≤done ∧ done≤Zlength xs) ∧ Zlength xs=Zlength ys ∧ total=DotProduct (sublist 0 done xs) (sublist 0 done ys)

theorem card_sum (lo hi : Int) (P : Int → Prop) : Card lo hi P=SumLib.sum (fun j:Int=>lo≤j ∧ j<hi) (fun j=>if P j then 1 else 0) := KP.card_indicator lo hi P
theorem card_bounds (lo hi : Int) (P : Int → Prop) (h:lo≤hi) : 0≤Card lo hi P ∧ Card lo hi P≤hi-lo := by
  rw[card_sum]
  have hb:=SumLib.sum_Z_range_bounds lo hi (fun j=>if P j then 1 else 0) 0 1 h (by intro j hj;dsimp only;split <;> omega)
  simpa only[Int.mul_zero,Int.mul_one] using hb
theorem card_zero (P : Int → Prop) : Card 0 0 P=0 := by rw[card_sum];exact SumLib.sum_Z_range_empty 0 0 _ (by omega)
theorem card_step (done : Int) (P : Int → Prop) (hd:0≤done) : Card 0 (done+1) P=Card 0 done P+(if P done then 1 else 0) := by
  rw[card_sum,card_sum,SumLib.sum_Z_range_extend_right 0 done _ hd]
theorem difference_step (qs : List (Int×Int)) (done k : Int) (hd:0≤done) : DifferenceValue qs (done+1) k=DifferenceValue qs done k+(if (Znth done qs (0,0)).1=k then 1 else 0)-(if (Znth done qs (0,0)).2+1=k then 1 else 0) := by
  unfold DifferenceValue
  rw[card_step done _ hd,card_step done _ hd]
  ring
theorem difference_bounds (qs : List (Int×Int)) (done k : Int) (hd:0≤done) : -done≤DifferenceValue qs done k ∧ DifferenceValue qs done k≤done := by
  have h1:=card_bounds 0 done (fun j=>(Znth j qs (0,0)).1=k) hd
  have h2:=card_bounds 0 done (fun j=>(Znth j qs (0,0)).2+1=k) hd
  unfold DifferenceValue;omega
theorem coverage_bounds (qs : List (Int×Int)) (k : Int) : 0≤QueryCoverage qs k ∧ QueryCoverage qs k≤Zlength qs := by
  have hh:=card_bounds 0 (Zlength qs) (fun j=>(Znth j qs (0,0)).1≤k ∧ k≤(Znth j qs (0,0)).2) (Zlength_nonneg qs)
  simpa only[Int.sub_zero] using hh

theorem difference_initial (qs : List (Int×Int)) (n : Int) (hn:0≤n) : DifferencePrefix qs n 0 (List.replicate (n+1).toNat 0) := by
  refine ⟨?_,⟨by omega,Zlength_nonneg qs⟩,?_⟩
  · unfold Zlength;rw[List.length_replicate];exact Int.toNat_of_nonneg (by omega)
  · intro k hk
    rw[Znth_repeat]
    unfold DifferenceValue
    rw[card_zero,card_zero];omega

theorem difference_update (qs : List (Int×Int)) (n done l r : Int) (ds : List Int)
    (hd:0≤done ∧ done<Zlength qs) (hl:0≤l ∧ l≤r ∧ r<n)
    (hql:(Znth done qs (0,0)).1=l) (hqr:(Znth done qs (0,0)).2=r)
    (hp:DifferencePrefix qs n done ds) :
    DifferencePrefix qs n (done+1) (replace_Znth (r+1) (Znth (r+1) ds 0-1) (replace_Znth l (Znth l ds 0+1) ds)) := by
  refine ⟨by rw[Zlength_replace_Znth,Zlength_replace_Znth];exact hp.1,⟨by omega,by omega⟩,?_⟩
  intro k hk
  have hds:Zlength ds=n+1 := hp.1
  have hlb:0≤l ∧ l<Zlength ds := ⟨hl.1,by omega⟩
  have hrb:0≤r+1 ∧ r+1<Zlength ds := ⟨by omega,by omega⟩
  have hkb:0≤k ∧ k<Zlength ds := ⟨hk.1,by omega⟩
  have hlen:Zlength (replace_Znth l (Znth l ds 0+1) ds)=Zlength ds := Zlength_replace_Znth _ _ _
  rw[difference_step qs done k hd.1,hql,hqr]
  by_cases hkl:k=l
  · subst k
    rw[Znth_replace_Znth_Diff 0 _ (r+1) l _ (by omega) (by omega) (by omega),Znth_replace_Znth_Same 0 ds l _ hlb,if_pos rfl,if_neg (by omega),hp.2.2 l ⟨hl.1,by omega⟩]
    omega
  · by_cases hkr:k=r+1
    · subst k
      rw[Znth_replace_Znth_Same 0 _ (r+1) _ (by omega),if_pos rfl,if_neg (by omega),hp.2.2 (r+1) ⟨by omega,by omega⟩]
      omega
    · rw[Znth_replace_Znth_Diff 0 _ (r+1) k _ (by omega) (by omega) (by omega),Znth_replace_Znth_Diff 0 ds l k _ hlb hkb (by omega),if_neg (by omega),if_neg (by omega),hp.2.2 k hk]
      omega

theorem coverage_recurrence (qs : List (Int×Int)) (k : Int)
    (hq:∀ j,0≤j ∧ j<Zlength qs → (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2) :
    QueryCoverage qs k=QueryCoverage qs (k-1)+DifferenceValue qs (Zlength qs) k := by
  unfold QueryCoverage DifferenceValue
  rw[card_sum,card_sum,card_sum,card_sum]
  rw[←SumLib.sum_Z_range_sub,←SumLib.sum_Z_range_add]
  apply SumLib.sum_ext
  intro j hj
  have hh:=hq j hj
  try dsimp only
  split <;> split <;> split <;> split <;> omega

theorem coverage_zero (qs : List (Int×Int))
    (hq:∀ j,0≤j ∧ j<Zlength qs → 0≤(Znth j qs (0,0)).1 ∧ (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2) :
    QueryCoverage qs 0=DifferenceValue qs (Zlength qs) 0 := by
  unfold QueryCoverage DifferenceValue
  rw[card_sum,card_sum,card_sum,←SumLib.sum_Z_range_sub]
  apply SumLib.sum_ext
  intro j hj
  have hh:=hq j hj
  try dsimp only
  split <;> split <;> split <;> omega
theorem coverage_initial (qs : List (Int×Int)) (n : Int) (ds : List Int) (hn:1≤n)
    (hq:∀ j,0≤j ∧ j<Zlength qs → 0≤(Znth j qs (0,0)).1 ∧ (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2)
    (hp:DifferencePrefix qs n (Zlength qs) ds) : CoveragePrefixState qs n 1 ds := by
  refine ⟨hp.1,⟨by omega,hn⟩,?_,?_⟩
  · intro k hk
    have he:k=0 := by omega
    subst k
    rw[hp.2.2 0 ⟨by omega,by omega⟩,coverage_zero qs hq]
  · intro k hk;exact hp.2.2 k ⟨by omega,hk.2⟩
theorem coverage_update (qs : List (Int×Int)) (n done : Int) (ds : List Int)
    (hd:done<n) (hq:∀ j,0≤j ∧ j<Zlength qs → (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2)
    (hp:CoveragePrefixState qs n done ds) :
    CoveragePrefixState qs n (done+1) (replace_Znth done (Znth done ds 0+Znth (done-1) ds 0) ds) := by
  rcases hp with ⟨hlen,hdr,hcov,hdiff⟩
  have hi:0≤done ∧ done<Zlength ds := ⟨by omega,by omega⟩
  refine ⟨by rw[Zlength_replace_Znth];exact hlen,⟨by omega,by omega⟩,?_,?_⟩
  · intro k hk
    by_cases he:k=done
    · subst k
      rw[Znth_replace_Znth_Same 0 ds done _ hi,hcov (done-1) ⟨by omega,by omega⟩,hdiff done ⟨by omega,by omega⟩,coverage_recurrence qs done hq]
      omega
    · rw[Znth_replace_Znth_Diff 0 ds done k _ hi ⟨hk.1,by omega⟩ (by omega)]
      exact hcov k ⟨hk.1,by omega⟩
  · intro k hk
    rw[Znth_replace_Znth_Diff 0 ds done k _ hi ⟨by omega,by omega⟩ (by omega)]
    exact hdiff k ⟨by omega,hk.2⟩
theorem coverage_state_bounds (qs : List (Int×Int)) (n done : Int) (ds : List Int) (hp:CoveragePrefixState qs n done ds) :
    ∀ k,0≤k ∧ k<n+1 → -Zlength qs≤Znth k ds 0 ∧ Znth k ds 0≤Zlength qs := by
  intro k hk
  by_cases hkd:k<done
  · rw[hp.2.2.1 k ⟨hk.1,hkd⟩]
    have hb:=coverage_bounds qs k
    have hn:=Zlength_nonneg qs
    omega
  · rw[hp.2.2.2 k ⟨by omega,by omega⟩]
    exact difference_bounds qs (Zlength qs) k (Zlength_nonneg qs)
theorem coverage_complete (qs : List (Int×Int)) (n : Int) (ds : List Int) (hp:CoveragePrefixState qs n n ds) : CoverageProfile qs n (sublist 0 n ds) := by
  have hn:0≤n ∧ n≤Zlength ds := ⟨by have hh:=hp.2.1;omega,by have hh:=hp.1;omega⟩
  refine ⟨ListLib.Zlength_sublist0 n ds hn,?_⟩
  intro k hk
  rw[show Znth k (sublist 0 n ds) 0=Znth k ds 0 from by simpa only[Int.add_zero] using ListLib.Znth_sublist 0 0 k n ds (by omega) (by omega)]
  exact hp.2.2.1 k hk
theorem profile_bounds (qs : List (Int×Int)) (n : Int) (ds : List Int) (hp:CoverageProfile qs n ds) : ∀ k,0≤k ∧ k<n → 0≤Znth k ds 0 ∧ Znth k ds 0≤Zlength qs := by
  intro k hk;rw[hp.2 k hk];exact coverage_bounds qs k

theorem dot_cons (x y : Int) (xs ys : List Int) : DotProduct (x::xs) (y::ys)=x*y+DotProduct xs ys := rfl
theorem insert_head (x : Int) (xs : List Int) (h:AUXLib.increasing_aux xs x) : AUXLib.list_insert x xs=x::xs := by
  cases xs with
  | nil => rfl
  | cons a xs => exact if_pos h.1
theorem dot_insert_le (x y : Int) (xs ys : List Int) (hx:AUXLib.increasing xs) (hy:AUXLib.increasing ys) (hl:Zlength xs=Zlength ys) :
    x*y+DotProduct xs ys≤DotProduct (AUXLib.list_insert x xs) (AUXLib.list_insert y ys) := by
  induction xs generalizing x y ys with
  | nil =>
    cases ys with
    | nil => simp only[AUXLib.list_insert,DotProduct,AUXLib.sum,List.zip_nil_left,List.zip_cons_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons];omega
    | cons b ys => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg ys;omega
  | cons a xs ih =>
    cases ys with
    | nil => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg xs;omega
    | cons b ys =>
      have hxs:=MA.sorted_tail a xs hx
      have hys:=MA.sorted_tail b ys hy
      have hlen:Zlength xs=Zlength ys := by rw[Zlength_cons,Zlength_cons] at hl;omega
      change AUXLib.increasing_aux xs a at hx
      change AUXLib.increasing_aux ys b at hy
      rw[dot_cons]
      unfold AUXLib.list_insert
      by_cases hxa:x≤a <;> by_cases hyb:y≤b
      · rw[if_pos hxa,if_pos hyb,dot_cons,dot_cons]
      · rw[if_pos hxa,if_neg hyb,dot_cons]
        have hh:=ih a y ys hxs hys hlen
        rw[insert_head a xs hx] at hh
        nlinarith
      · rw[if_neg hxa,if_pos hyb,dot_cons]
        have hh:=ih x b ys hxs hys hlen
        rw[insert_head b ys hy] at hh
        nlinarith
      · rw[if_neg hxa,if_neg hyb,dot_cons]
        have hh:=ih x y ys hxs hys hlen
        omega
theorem dot_sort_le (xs ys : List Int) (hl:Zlength xs=Zlength ys) : DotProduct xs ys≤DotProduct (AUXLib.sort xs) (AUXLib.sort ys) := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact le_rfl
    | cons y ys => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg ys;omega
  | cons x xs ih => cases ys with
    | nil => rw[Zlength_nil,Zlength_cons] at hl;have hn:=Zlength_nonneg xs;omega
    | cons y ys =>
      have hlen:Zlength xs=Zlength ys := by rw[Zlength_cons,Zlength_cons] at hl;omega
      rw[dot_cons]
      apply le_trans (add_le_add_left (ih ys hlen) (x*y))
      apply dot_insert_le x y (AUXLib.sort xs) (AUXLib.sort ys) (AUXLib.sort_list_increasing xs) (AUXLib.sort_list_increasing ys)
      have hx:=congrArg Int.ofNat (AUXLib.sort_list_perm xs).length_eq
      have hy:=congrArg Int.ofNat (AUXLib.sort_list_perm ys).length_eq
      change Zlength xs=Zlength (AUXLib.sort xs) at hx
      change Zlength ys=Zlength (AUXLib.sort ys) at hy
      omega
theorem dot_sorted_max (xs ys xs' ys' : List Int) (hl:Zlength xs=Zlength ys)
    (hx:AUXLib.increasing xs) (hy:AUXLib.increasing ys) (hpx:xs.Perm xs') (hpy:ys.Perm ys') : DotProduct xs' ys'≤DotProduct xs ys := by
  have hxl:Zlength xs=Zlength xs' := congrArg Int.ofNat hpx.length_eq
  have hyl:Zlength ys=Zlength ys' := congrArg Int.ofNat hpy.length_eq
  have hb:=dot_sort_le xs' ys' (by omega)
  have hsx:=MA.sorted_unique (AUXLib.sort xs') xs (AUXLib.sort_list_increasing xs') hx ((AUXLib.sort_list_perm xs').symm.trans hpx.symm)
  have hsy:=MA.sorted_unique (AUXLib.sort ys') ys (AUXLib.sort_list_increasing ys') hy ((AUXLib.sort_list_perm ys').symm.trans hpy.symm)
  rw[hsx,hsy] at hb
  exact hb
theorem dot_transport (ys ys' : List Int) (hp:ys.Perm ys') (xs : List Int) (hl:Zlength xs=Zlength ys) : ∃ xs',xs.Perm xs' ∧ DotProduct xs ys=DotProduct xs' ys' := by
  induction hp generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[],List.Perm.refl [],rfl⟩
    | cons a xs => rw[Zlength_cons,Zlength_nil] at hl;have hn:=Zlength_nonneg xs;omega
  | @cons y ys ys' hp ih =>
    cases xs with
    | nil => rw[Zlength_cons,Zlength_nil] at hl;have hn:=Zlength_nonneg ys;omega
    | cons a xs =>
      have hlen:Zlength xs=Zlength ys := by rw[Zlength_cons,Zlength_cons] at hl;omega
      obtain ⟨xs',hpx,he⟩:=ih xs hlen
      exact ⟨a::xs',hpx.cons a,by rw[dot_cons,dot_cons,he]⟩
  | swap y z ys =>
    cases xs with
    | nil => simp only[Zlength_cons,Zlength_nil] at hl;have hn:=Zlength_nonneg ys;omega
    | cons a xs => cases xs with
      | nil => simp only[Zlength_cons,Zlength_nil] at hl;have hn:=Zlength_nonneg ys;omega
      | cons b xs => exact ⟨b::a::xs,List.Perm.swap _ _ _,by rw[dot_cons,dot_cons,dot_cons,dot_cons];ring⟩
  | @trans ys ys' ys'' hp hq ih1 ih2 =>
    obtain ⟨xs',hpx,he⟩:=ih1 xs hl
    have hxlen:Zlength xs=Zlength xs' := congrArg Int.ofNat hpx.length_eq
    have hylen:Zlength ys=Zlength ys' := congrArg Int.ofNat hp.length_eq
    obtain ⟨xs'',hpx',he'⟩:=ih2 xs' (by omega)
    exact ⟨xs'',hpx.trans hpx',he.trans he'⟩
theorem dot_sum (xs ys : List Int) (hl:Zlength xs=Zlength ys) : DotProduct xs ys=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength xs) (fun i=>Znth i xs 0*Znth i ys 0) := by
  unfold DotProduct
  rw[SumLib.list_sum_map_combine_as_Z_range_sum 0 0 (fun x y:Int=>x*y) xs ys,min_eq_left (le_of_eq hl)]
theorem interval_indicator (lo hi n : Int) (f : Int → Int) (h:0≤lo ∧ lo≤hi ∧ hi≤n) :
    SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f=SumLib.sum (fun i:Int=>0≤i ∧ i<n) (fun i=>if lo≤i ∧ i<hi then f i else 0) := by
  rw[SumLib.sum_Z_range_split 0 lo n _ ⟨h.1,by omega⟩,SumLib.sum_Z_range_split lo hi n _ ⟨h.2.1,h.2.2⟩]
  have hleft:SumLib.sum (fun i:Int=>0≤i ∧ i<lo) (fun i=>if lo≤i ∧ i<hi then f i else 0)=0 := by
    apply SumLib.sum_Z_range_eq_zero
    intro i hi'
    exact if_neg (by omega)
  have hright:SumLib.sum (fun i:Int=>hi≤i ∧ i<n) (fun i=>if lo≤i ∧ i<hi then f i else 0)=0 := by
    apply SumLib.sum_Z_range_eq_zero
    intro i hi'
    exact if_neg (by omega)
  rw[hleft,hright,Int.zero_add,Int.add_zero]
  apply SumLib.sum_ext
  intro i hi'
  exact (if_pos hi').symm
theorem query_total_dot (arr coverage : List Int) (qs : List (Int×Int))
    (hp:CoverageProfile qs (Zlength arr) coverage)
    (hq:∀ j,0≤j ∧ j<Zlength qs → (0≤(Znth j qs (0,0)).1 ∧ (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2) ∧ (Znth j qs (0,0)).2<Zlength arr) : QueryReplyTotal arr qs=DotProduct arr coverage := by
  unfold QueryReplyTotal
  rw[SumLib.list_sum_map_as_Z_range_sum (0,0),dot_sum arr coverage hp.1.symm]
  have he:SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength qs) (fun j=>AUXLib.sum (sublist (Znth j qs (0,0)).1 ((Znth j qs (0,0)).2+1) arr))=
      SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength qs) (fun j=>SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength arr) (fun i=>if (Znth j qs (0,0)).1≤i ∧ i≤(Znth j qs (0,0)).2 then Znth i arr 0 else 0)) := by
    apply SumLib.sum_ext
    intro j hj
    have hb:=hq j hj
    rw[SumLib.list_sum_sublist_as_Z_range_sum arr _ _ ⟨hb.1.1,by omega⟩ (by omega),interval_indicator _ _ (Zlength arr) _ ⟨hb.1.1,by omega,by omega⟩]
    apply SumLib.sum_ext
    intro i hi
    by_cases h:(Znth j qs (0,0)).1≤i ∧ i≤(Znth j qs (0,0)).2
    · rw[if_pos h,if_pos (by omega)]
    · rw[if_neg h,if_neg (by omega)]
  rw[he,SumLib.sum_Z_rect_swap]
  apply SumLib.sum_ext
  intro i hi
  rw[hp.2 i hi]
  unfold QueryCoverage
  rw[card_sum,←SumLib.sum_Z_range_factor_l]
  apply SumLib.sum_ext
  intro j hj
  by_cases h:(Znth j qs (0,0)).1≤i ∧ i≤(Znth j qs (0,0)).2 <;> simp only[h,and_self,ite_true,ite_false,Int.mul_one,Int.mul_zero]
theorem sorted_spec (values sorted coverage sorted_counts : List Int) (qs : List (Int×Int))
    (hv:values.Perm sorted) (hc:coverage.Perm sorted_counts) (hs:AUXLib.increasing sorted) (hsc:AUXLib.increasing sorted_counts)
    (hp:CoverageProfile qs (Zlength values) coverage)
    (hq:∀ j,0≤j ∧ j<Zlength qs → (0≤(Znth j qs (0,0)).1 ∧ (Znth j qs (0,0)).1≤(Znth j qs (0,0)).2) ∧ (Znth j qs (0,0)).2<Zlength values) :
    Spec values qs (DotProduct sorted sorted_counts) := by
  have hvl:Zlength values=Zlength sorted := congrArg Int.ofNat hv.length_eq
  have hcl:Zlength coverage=Zlength sorted_counts := congrArg Int.ofNat hc.length_eq
  have hpl:=hp.1
  obtain ⟨arr,harr,he⟩:=dot_transport sorted_counts coverage hc.symm sorted (by omega)
  have hal:Zlength arr=Zlength values := by have hh:=congrArg Int.ofNat harr.length_eq;change Zlength sorted=Zlength arr at hh;omega
  have hat:QueryReplyTotal arr qs=DotProduct arr coverage := query_total_dot arr coverage qs (by rw[hal];exact hp) (by rw[hal];exact hq)
  refine ⟨arr,⟨hv.trans harr,?_⟩,hat.trans he.symm⟩
  intro other hother
  have hol:Zlength other=Zlength values := (congrArg Int.ofNat hother.length_eq).symm
  change QueryReplyTotal other qs≤QueryReplyTotal arr qs
  rw[hat,←he,query_total_dot other coverage qs (by rw[hol];exact hp) (by rw[hol];exact hq)]
  exact dot_sorted_max sorted sorted_counts other coverage (by omega) hs hsc (hv.symm.trans hother) hc.symm
theorem dot_prefix_sum (xs ys : List Int) (i : Int) (hl:Zlength xs=Zlength ys) (hi:0≤i ∧ i≤Zlength xs) :
    DotProduct (sublist 0 i xs) (sublist 0 i ys)=SumLib.sum (fun j:Int=>0≤j ∧ j<i) (fun j=>Znth j xs 0*Znth j ys 0) := by
  have hx:=ListLib.Zlength_sublist0 i xs hi
  have hy:=ListLib.Zlength_sublist0 i ys (show 0≤i ∧ i≤Zlength ys by omega)
  change Zlength (sublist 0 i xs)=i at hx
  change Zlength (sublist 0 i ys)=i at hy
  rw[dot_sum _ _ (hx.trans hy.symm),hx]
  apply SumLib.sum_ext
  intro j hj
  rw[ListLib.Znth_sublist 0 0 j i xs (by omega) (by omega),ListLib.Znth_sublist 0 0 j i ys (by omega) (by omega)]
  simp only[Int.add_zero]
theorem dot_initial (xs ys : List Int) (hl:Zlength xs=Zlength ys) : DotProductPrefix xs ys 0 0 := by
  refine ⟨⟨by omega,Zlength_nonneg xs⟩,hl,?_⟩
  rw[dot_prefix_sum xs ys 0 hl ⟨by omega,Zlength_nonneg xs⟩,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
theorem dot_step (xs ys : List Int) (i answer : Int) (hi:i<Zlength xs) (hp:DotProductPrefix xs ys i answer) :
    DotProductPrefix xs ys (i+1) (answer+Znth i xs 0*Znth i ys 0) := by
  refine ⟨⟨by have h:=hp.1;omega,by omega⟩,hp.2.1,?_⟩
  rw[hp.2.2,dot_prefix_sum xs ys i hp.2.1 hp.1,dot_prefix_sum xs ys (i+1) hp.2.1 ⟨by have h:=hp.1;omega,by omega⟩,SumLib.sum_Z_range_extend_right 0 i _ hp.1.1]
theorem dot_complete (xs ys : List Int) (answer : Int) (hp:DotProductPrefix xs ys (Zlength xs) answer) : answer=DotProduct xs ys := by
  rw[hp.2.2,dot_prefix_sum xs ys (Zlength xs) hp.2.1 hp.1,dot_sum xs ys hp.2.1]
theorem perm_bounds (xs ys : List Int) (lo hi : Int) (hp:xs.Perm ys)
    (hb:∀ i,0≤i ∧ i<Zlength xs → lo≤Znth i xs 0 ∧ Znth i xs 0≤hi) :
    ∀ i,0≤i ∧ i<Zlength ys → lo≤Znth i ys 0 ∧ Znth i ys 0≤hi := by
  have hxs:Forall (fun x=>lo≤x ∧ x≤hi) xs := (Forall_Znth _ 0 xs).mpr hb
  have hys:Forall (fun x=>lo≤x ∧ x≤hi) ys := Forall.iff_forall_mem.mpr (by intro x hx;exact hxs.mem (hp.mem_iff.mpr hx))
  exact (Forall_Znth _ 0 ys).mp hys

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P043_276C_little_girl_and_maximum_sum_lib
