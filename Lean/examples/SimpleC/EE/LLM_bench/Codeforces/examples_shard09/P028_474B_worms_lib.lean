import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib
open AUXLib
noncomputable def sum_range (lo hi : Int) (f : Int → Int) : Int := SumLib.sum (fun i : Int => lo≤i ∧ i<hi+1) f

def Pre (piles queries : List Int) : Prop := Forall (fun q => 1≤q ∧ q≤piles.foldr (·+·) 0) queries
noncomputable def Spec (piles queries out : List Int) : Prop :=
  Zlength out=Zlength queries ∧ ∀ j, 0≤j ∧ j<Zlength queries →
    (1≤Znth j out 0 ∧ Znth j out 0≤Zlength piles) ∧
    sum_range 0 (Znth j out 0-2) (fun i => Znth i piles 0)<Znth j queries 0 ∧
    Znth j queries 0≤sum_range 0 (Znth j out 0-1) (fun i => Znth i piles 0)
noncomputable def PrefixSumsPrefix (piles pref : List Int) : Prop :=
  (1≤Zlength pref ∧ Zlength pref≤Zlength piles+1) ∧
  ∀ i, 0≤i ∧ i<Zlength pref → Znth i pref 0=sum_range 0 (i-1) (fun k => Znth k piles 0)
noncomputable def PrefixSums (piles pref : List Int) : Prop :=
  Zlength pref=Zlength piles+1 ∧
  ∀ i, 0≤i ∧ i≤Zlength piles → Znth i pref 0=sum_range 0 (i-1) (fun k => Znth k piles 0)
noncomputable def PileIndex (piles : List Int) (q r : Int) : Prop :=
  (1≤r ∧ r≤Zlength piles) ∧ sum_range 0 (r-2) (fun i => Znth i piles 0)<q ∧
  q≤sum_range 0 (r-1) (fun i => Znth i piles 0)

theorem sum_range_zero (f : Int → Int) : sum_range 0 (-1) f=0 := by
  unfold sum_range
  exact SumLib.sum_Z_range_empty _ _ _ (by omega)

theorem sum_range_succ (i : Int) (f : Int → Int) (hi : 0≤i) :
    sum_range 0 i f=sum_range 0 (i-1) f+f i := by
  unfold sum_range
  rw [show i-1+1=i by omega]
  exact SumLib.sum_Z_range_extend_right 0 i f hi

theorem sum_range_upper_bound (piles : List Int) (n i : Int)
    (hn : n=Zlength piles) (hi : 0≤i ∧ i<n)
    (hb : ∀ k, 0≤k ∧ k<n → 1≤Znth k piles 0 ∧ Znth k piles 0≤1000) :
    0≤sum_range 0 i (fun k => Znth k piles 0) ∧ sum_range 0 i (fun k => Znth k piles 0)≤1000*(i+1) := by
  have h := SumLib.sum_Z_range_bounds 0 (i+1) (fun k => Znth k piles 0) 0 1000 (by omega) (by intro k hk;change 0≤Znth k piles 0 ∧ Znth k piles 0≤1000;have := hb k (by omega);omega)
  change 0≤SumLib.sum (fun k : Int => 0≤k ∧ k<i+1) (fun k => Znth k piles 0) ∧ _
  unfold sum_range
  omega

theorem prefix_sums_nil (piles : List Int) (hn : 0≤Zlength piles) : PrefixSumsPrefix piles [0] := by
  refine ⟨?_,?_⟩
  · change (1:Int)≤1 ∧ 1≤Zlength piles+1;omega
  · intro j hj
    change 0≤j ∧ j<1 at hj
    have he : j=0 := by omega
    subst j
    change 0=sum_range 0 (-1) (fun k => Znth k piles 0)
    exact (sum_range_zero _).symm

theorem prefix_sums_extend (piles pref : List Int) (i : Int)
    (hl : Zlength pref=i+1) (hi : 0≤i ∧ i<Zlength piles) (hp : PrefixSumsPrefix piles pref) :
    PrefixSumsPrefix piles (pref++[Znth i pref 0+Znth i piles 0]) := by
  have hlen : Zlength (pref++[Znth i pref 0+Znth i piles 0])=i+2 := by rw [Zlength_app];change Zlength pref+1=i+2;omega
  refine ⟨by omega,?_⟩
  intro j hj
  by_cases hjp : j<Zlength pref
  · have he : Znth j (pref++[Znth i pref 0+Znth i piles 0]) 0=Znth j pref 0 := ListLib.app_Znth1 0 _ _ _ ⟨hj.1,hjp⟩
    rw [he]
    exact hp.2 j ⟨hj.1,hjp⟩
  · have he : j=i+1 := by omega
    subst j
    rw [app_Znth2 0 pref _ (i+1) (by omega),show i+1-Zlength pref=0 by omega]
    change Znth i pref 0+Znth i piles 0=sum_range 0 (i+1-1) (fun k => Znth k piles 0)
    rw [show i+1-1=i by omega,sum_range_succ i _ hi.1,hp.2 i (by omega)]

theorem replace_app_last (pref : List Int) (old value : Int) :
    replace_Znth (Zlength pref) value (pref++[old])=pref++[value] := by
  rw [replace_Znth_app_r _ _ _ _ (by omega),replace_Znth_nothing _ _ _ (by omega)]
  rw [Int.sub_self]
  rfl

theorem prefix_sums_complete (piles pref : List Int) (hl : Zlength pref=Zlength piles+1)
    (hp : PrefixSumsPrefix piles pref) : PrefixSums piles pref := by
  exact ⟨hl,fun i hi => hp.2 i (by omega)⟩

theorem query_bound_by_prefix_total (piles queries pref : List Int) (n i : Int)
    (hp : Pre piles queries) (hn : n=Zlength piles) (hn0 : 0≤n)
    (hi : 0≤i ∧ i<Zlength queries) (hs : PrefixSums piles pref) : Znth i queries 0≤Znth n pref 0 := by
  have hq := (Forall_Znth (fun q => 1≤q ∧ q≤piles.foldr (·+·) 0) 0 queries).mp hp i hi
  have he := hs.2 n (by omega)
  have hsum := SumLib.list_sum_as_Z_range_sum piles
  change piles.foldr (·+·) 0=SumLib.sum (fun k : Int => 0≤k ∧ k<Zlength piles) (fun k => Znth k piles 0) at hsum
  unfold sum_range at he
  rw [show n-1+1=Zlength piles by omega,←hsum] at he
  omega

theorem pile_index_append (piles queries result : List Int) (i retval : Int)
    (hl : Zlength result=i)
    (hp : ∀ j, 0≤j ∧ j<i → PileIndex piles (Znth j queries 0) (Znth j result 0))
    (hc : PileIndex piles (Znth i queries 0) retval) :
    ∀ j, 0≤j ∧ j<i+1 → PileIndex piles (Znth j queries 0) (Znth j (result++[retval]) 0) := by
  intro j hj
  by_cases hji : j<i
  · have he : Znth j (result++[retval]) 0=Znth j result 0 := ListLib.app_Znth1 0 _ _ _ (by change 0≤j ∧ j<Zlength result;omega)
    rw [he]
    exact hp j ⟨hj.1,hji⟩
  · have he : j=i := by omega
    subst j
    rw [app_Znth2 0 result _ i (by omega),show i-Zlength result=0 by omega]
    exact hc
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P028_474B_worms_lib
