import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
open AUXLib
open scoped BigOperators
namespace Basket
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib (permutation_iso interval_sum_lower permutation_bounds)
end Basket
namespace Load
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib (range_length range_nth)
end Load

def FishingValue (c:Int) : Int := if c=49 then 1 else -1
noncomputable def BlockSum (f:List Int) (lo hi:Int) : Int := SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>FishingValue (Znth i f 48))
noncomputable def WeightedScore (f cuts:List Int) (base:Int) : Int :=
  SumLib.sum (fun g:Int=>0≤g ∧ g<Zlength cuts-1) (fun g=>(base+g)*BlockSum f (Znth g cuts 0) (Znth (g+1) cuts 0))
noncomputable def FishingScore (f cuts:List Int) (score:Int) : Prop :=
  2≤Zlength cuts ∧ Znth 0 cuts 0=0 ∧ Znth (Zlength cuts-1) cuts 0=Zlength f ∧ mono_inc cuts ∧ score=WeightedScore f cuts 0
def Pre (k:Int) (f:List Int) : Prop := (2≤Zlength f ∧ Zlength f≤200000) ∧ (1≤k ∧ k≤1000000000) ∧ Forall (fun c=>c=48 ∨ c=49) f
noncomputable def Spec (k:Int) (f:List Int) (out:Int) : Prop :=
  (out= -1 ∧ ∀cuts score,¬(FishingScore f cuts score ∧ k≤score)) ∨
  (∃cuts score,FishingScore f cuts score ∧ k≤score ∧ out=Zlength cuts-1) ∧
    ∀cuts score,FishingScore f cuts score→ k≤score→ out≤Zlength cuts-1
def SuffixGain (f:List Int) (cut:Int) : Int := ((sublist cut (Zlength f) f).map FishingValue).foldr (·+·) 0
def FishingGains (f:List Int) : List Int := (SumLib.Zrange 1 (Zlength f)).map (SuffixGain f)
def GainBuildState (f:List Int) (next:Int) (built:List Int) (current:Int) : Prop :=
  built=sublist next (Zlength f-1) (FishingGains f) ∧ current=SuffixGain f next
def PreparedGains (f gains:List Int) : Prop := (FishingGains f).Perm gains ∧ decreasing gains
def GainSearchState (k:Int) (gains:List Int) (next total:Int) : Prop :=
  total=(sublist 0 next gains).foldr (·+·) 0 ∧ ∀count,0≤count ∧ count≤next→ (sublist 0 count gains).foldr (·+·) 0<k
def FishingSearchResult (k:Int) (f gains:List Int) (out:Int) : Prop :=
  (out= -1 ∧ ∀count,0≤count ∧ count≤Zlength gains→ (sublist 0 count gains).foldr (·+·) 0<k) ∨
  (2≤out ∧ out≤Zlength f) ∧ k≤(sublist 0 (out-1) gains).foldr (·+·) 0 ∧
    ∀count,0≤count ∧ count<out-1→ (sublist 0 count gains).foldr (·+·) 0<k

theorem value_bounds (x:Int) : -1≤FishingValue x ∧ FishingValue x≤1 := by
  unfold FishingValue;split_ifs <;> omega

theorem slice_sum (f:List Int) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength f) :
    ((sublist lo hi f).map FishingValue).foldr (·+·) 0=BlockSum f lo hi := by
  have hlen:Zlength (sublist lo hi f)=hi-lo := ListLib.Zlength_sublist lo hi f hl hh
  have he:((sublist lo hi f).map FishingValue).foldr (·+·) 0=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength (sublist lo hi f)) (fun i=>FishingValue (Znth i (sublist lo hi f) 48)) := SumLib.list_sum_map_as_Z_range_sum 48 FishingValue _
  rw[he,hlen]
  calc
    _=SumLib.sum (fun i:Int=>0≤i ∧ i<hi-lo) (fun i=>FishingValue (Znth (i+lo) f 48)) := by
      apply SumLib.sum_Z_range_ext
      intro i hi'
      rw[Znth_sublist 48 lo i hi f hl.1 hi']
    _=BlockSum f lo hi := by
      have hs:=SumLib.sum_Z_range_shift 0 (hi-lo) lo (fun i=>FishingValue (Znth i f 48))
      rw[Int.zero_add,show hi-lo+lo=hi by omega] at hs
      exact hs.symm

theorem suffix_as_block (f:List Int) (cut:Int) (hc:0≤cut ∧ cut≤Zlength f) : SuffixGain f cut=BlockSum f cut (Zlength f) := slice_sum f cut (Zlength f) hc (le_refl _)
theorem suffix_end (f:List Int) : SuffixGain f (Zlength f)=0 := by
  rw[suffix_as_block f _ ⟨Zlength_nonneg f,le_refl _⟩]
  exact SumLib.sum_Z_range_empty _ _ _ (le_refl _)

theorem block_difference (f:List Int) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength f) :
    BlockSum f lo hi=SuffixGain f lo-SuffixGain f hi := by
  rw[suffix_as_block f lo (by omega),suffix_as_block f hi (by omega)]
  have he:=SumLib.sum_Z_range_split lo hi (Zlength f) (fun i=>FishingValue (Znth i f 48)) ⟨hl.2,hh⟩
  change BlockSum f lo (Zlength f)=BlockSum f lo hi+BlockSum f hi (Zlength f) at he
  omega

theorem weighted_single (f:List Int) (x base:Int) : WeightedScore f [x] base=0 := by
  change SumLib.sum (fun g:Int=>0≤g ∧ g<0) _=0
  exact SumLib.sum_Z_range_empty _ _ _ (le_refl _)

theorem weighted_cons (f:List Int) (x y base:Int) (ys:List Int) :
    WeightedScore f (x::y::ys) base=base*BlockSum f x y+WeightedScore f (y::ys) (base+1) := by
  unfold WeightedScore
  have hlen:Zlength (x::y::ys)-1=Zlength (y::ys) := by rw[Zlength_cons];omega
  rw[hlen,SumLib.sum_Z_range_cons 0 (Zlength (y::ys)) _ (by rw[Zlength_cons];have :=Zlength_nonneg ys;omega)]
  simp only[Znth0_cons,Int.add_zero]
  change base*BlockSum f x y+SumLib.sum (fun g:Int=>0+1≤g ∧ g<Zlength (y::ys)) (fun g=>(base+g)*BlockSum f (Znth g (x::y::ys) 0) (Znth (g+1) (x::y::ys) 0))=_
  congr 1
  have he:Zlength (y::ys)=(Zlength (y::ys)-1)+1 := by omega
  have hs:=SumLib.sum_Z_range_shift_1 0 (Zlength (y::ys)-1) (fun g=>(base+g)*BlockSum f (Znth g (x::y::ys) 0) (Znth (g+1) (x::y::ys) 0))
  rw[←he] at hs
  rw[hs]
  apply SumLib.sum_Z_range_ext
  intro g hg
  rw[Znth_cons 0 (g+1) x (y::ys) (by omega),Znth_cons 0 (g+1+1) x (y::ys) (by omega)]
  simp only[Int.add_sub_cancel]
  congr 1
  omega

theorem weighted_suffix (f:List Int) (x:Int) (xs:List Int) (base:Int)
    (horder:(x::xs).Pairwise (·<·)) (hbound:∀y,y∈x::xs→ 0≤y ∧ y≤Zlength f)
    (hlast:(x::xs).getLast?=some (Zlength f)) :
    WeightedScore f (x::xs) base=base*SuffixGain f x+(xs.map (SuffixGain f)).foldr (·+·) 0 := by
  induction xs generalizing x base with
  | nil =>
    have he:x=Zlength f := Option.some.inj hlast
    rw[he,weighted_single,suffix_end]
    simp only[List.map_nil,List.foldr_nil,Int.mul_zero,Int.zero_add]
  | cons y ys ih =>
    have hpair:=List.pairwise_cons.mp horder
    have hxy:=hpair.1 y (List.mem_cons_self ..)
    have hx:=hbound x (List.mem_cons_self ..)
    have hy:=hbound y (List.mem_cons_of_mem x (List.mem_cons_self ..))
    have hb':∀z,z∈y::ys→ 0≤z ∧ z≤Zlength f := fun z hz=>hbound z (List.mem_cons_of_mem x hz)
    have hlast':(y::ys).getLast?=some (Zlength f) := hlast
    rw[weighted_cons,block_difference f x y ⟨hx.1,by omega⟩ hy.2,ih y (base+1) hpair.2 hb' hlast']
    simp only[List.map_cons,List.foldr_cons]
    ring

theorem strict_pairwise (xs:List Int) : mono_inc xs ↔ xs.Pairwise (·<·) := by
  induction xs with
  | nil => exact ⟨fun _=>List.Pairwise.nil,fun _=>mono_inc_nil⟩
  | cons x xs ih => rw[mono_inc_cons,List.pairwise_cons,Forall.iff_forall_mem,ih]

theorem last_read (x:Int) (xs:List Int) :
    (x::xs).getLast?=some (Znth (Zlength (x::xs)-1) (x::xs) 0) := by
  rw[List.getLast?_eq_getElem?]
  have hb:(x::xs).length-1<(x::xs).length := by simp only[List.length_cons];omega
  have hi:(Zlength (x::xs)-1).toNat=(x::xs).length-1 := by simp only[Zlength,Int.ofNat_eq_coe,List.length_cons,Nat.cast_add,Nat.cast_one,Int.add_sub_cancel,Int.toNat_natCast,Nat.add_sub_cancel]
  rw[Znth,hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb]
  rfl

theorem mapped_finset_sum (xs:List Int) (g:Int→Int) (hn:xs.Nodup) :
    (xs.map g).foldr (·+·) 0=∑x∈xs.toFinset,g x := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx,ht⟩
    rw[List.map_cons,List.foldr_cons,List.toFinset_cons,Finset.sum_insert (by simpa only[List.mem_toFinset] using hx),ih ht]

theorem range_finset_sum (lo hi:Int) (g:Int→Int) :
    SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) g=∑i∈Finset.Ico lo hi,g i := by
  have he:(SumLib.Zrange lo hi).toFinset=Finset.Ico lo hi := by
    ext i; simp only[List.mem_toFinset,Finset.mem_Ico,←SumLib.In_Zrange]
  rw[←he,←mapped_finset_sum _ g (SumLib.NoDup_Zrange lo hi),List.foldr_map]
  rfl

theorem cuts_decompose (f cuts:List Int) (score:Int) (hs:FishingScore f cuts score) :
    ∃mid:List Int,cuts=0::(mid++[Zlength f]) ∧ mid.Pairwise (·<·) ∧
      (∀x,x∈mid→1≤x ∧ x<Zlength f) ∧ score=(mid.map (SuffixGain f)).foldr (·+·) 0 := by
  rcases hs with ⟨hlen,hfirst,hlast,hmono,hscore⟩
  cases cuts with
  | nil => simp only[Zlength_nil] at hlen;omega
  | cons x xs =>
    rw[Znth0_cons] at hfirst
    subst x
    have hlast':(0::xs).getLast?=some (Zlength f) := (last_read 0 xs).trans (congrArg some hlast)
    have hxs:xs≠[] := by intro he;rw[he,Zlength_cons,Zlength_nil] at hlen;omega
    have hxl:xs.getLast?=some (Zlength f) := by cases xs with | nil => contradiction | cons y ys => exact hlast'
    obtain ⟨mid,he⟩:=List.getLast?_eq_some_iff.mp hxl
    subst xs
    have hp:=(strict_pairwise _).mp hmono
    rcases List.pairwise_cons.mp hp with ⟨hpos,ht⟩
    rcases List.pairwise_append.mp ht with ⟨hm,_,hcross⟩
    have hb:∀x,x∈mid→1≤x ∧ x<Zlength f := by
      intro x hx
      exact ⟨by have :=hpos x (List.mem_append_left _ hx);omega,hcross x hx _ (List.mem_cons_self ..)⟩
    refine ⟨mid,rfl,hm,hb,?_⟩
    have hn:0<Zlength f := hpos _ (List.mem_append_right _ (List.mem_cons_self ..))
    have hbound:∀x,x∈0::(mid++[Zlength f])→0≤x ∧ x≤Zlength f := by
      intro x hx
      simp only[List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|hx|rfl
      · omega
      · have :=hb x hx;omega
      · omega
    rw[hscore,weighted_suffix f 0 (mid++[Zlength f]) 0 hp hbound hlast']
    rw[List.map_append,SumLib.fold_Zsum_app]
    simp only[Int.zero_mul,Int.zero_add,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,suffix_end,Int.add_zero]

theorem cuts_construct (f:List Int) (mid:List Int) (hn:0<Zlength f)
    (hp:mid.Pairwise (·<·)) (hb:∀x,x∈mid→1≤x ∧ x<Zlength f) :
    FishingScore f (0::(mid++[Zlength f])) ((mid.map (SuffixGain f)).foldr (·+·) 0) := by
  have hpair:(0::(mid++[Zlength f])).Pairwise (·<·) := by
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · have :=hb x hx;omega
      · have he:=List.mem_singleton.mp hx;omega
    · apply List.pairwise_append.mpr
      exact ⟨hp,List.pairwise_singleton _ _,fun x hx y hy=>by have :=hb x hx;have :=List.mem_singleton.mp hy;omega⟩
  have hlast:(0::(mid++[Zlength f])).getLast?=some (Zlength f) := by
    apply List.getLast?_eq_some_iff.mpr
    exact ⟨0::mid,rfl⟩
  have hbound:∀x,x∈0::(mid++[Zlength f])→0≤x ∧ x≤Zlength f := by
    intro x hx
    simp only[List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|hx|rfl
    · omega
    · have :=hb x hx;omega
    · omega
  refine ⟨?_,rfl,?_,(strict_pairwise _).mpr hpair,?_⟩
  · rw[Zlength_cons,Zlength_app,Zlength_cons,Zlength_nil];have :=Zlength_nonneg mid;omega
  · exact Option.some.inj ((last_read 0 _).symm.trans hlast)
  · rw[weighted_suffix f 0 _ 0 hpair hbound hlast,List.map_append,SumLib.fold_Zsum_app]
    simp only[Int.zero_mul,Int.zero_add,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,suffix_end,Int.add_zero]

theorem gains_length (f:List Int) (hn:1≤Zlength f) : Zlength (FishingGains f)=Zlength f-1 := by
  unfold FishingGains SumLib.Zrange
  have hm:Zlength ((SumLib.Zrange_aux 1 (Zlength f-1).toNat).map (SuffixGain f))=Zlength (SumLib.Zrange_aux 1 (Zlength f-1).toNat) := ListLib.Zlength_map _ _
  rw[hm,Load.range_length]
  omega

theorem gains_read (f:List Int) (i:Int) (hi:0≤i ∧ i<Zlength f-1) :
    Znth i (FishingGains f) 0=SuffixGain f (i+1) := by
  have hlen:Zlength (SumLib.Zrange 1 (Zlength f))=Zlength f-1 := by
    unfold SumLib.Zrange;rw[Load.range_length];omega
  have he:=ListLib.Znth_map (SuffixGain f) (SumLib.Zrange 1 (Zlength f)) i 0 0 (by omega : 0≤i ∧ i<Zlength (SumLib.Zrange 1 (Zlength f)))
  change Znth i (FishingGains f) 0=SuffixGain f (Znth i (SumLib.Zrange 1 (Zlength f)) 0) at he
  rw[he]
  unfold SumLib.Zrange
  rw[Load.range_nth]
  · congr 1;omega
  · omega

theorem prefix_sum (g:List Int) (count:Int) (hc:0≤count ∧ count≤Zlength g) :
    (sublist 0 count g).foldr (·+·) 0=∑i∈Finset.Ico 0 count,Znth i g 0 := by
  have hs:=SumLib.list_sum_sublist_as_Z_range_sum g 0 count ⟨by omega,hc.1⟩ hc.2
  change (sublist 0 count g).foldr (·+·) 0=SumLib.sum (fun i:Int=>0≤i ∧ i<count) (fun i=>Znth i g 0) at hs
  exact hs.trans (range_finset_sum 0 count _)

def Selection (xs:List Int) (count total:Int) : Prop := ∃s:Finset Int,
  (∀i,i∈s→0≤i ∧ i<Zlength xs) ∧ (s.card:Int)=count ∧ (∑i∈s,Znth i xs 0)=total

theorem selection_bounds (xs:List Int) (count total:Int) (h:Selection xs count total) : 0≤count ∧ count≤Zlength xs := by
  rcases h with ⟨s,hb,hc,_⟩
  have hs:s⊆Finset.Ico 0 (Zlength xs) := fun i hi=>Finset.mem_Ico.mpr (hb i hi)
  have hh:=Finset.card_le_card hs
  rw[Int.card_Ico] at hh
  have hn:=Zlength_nonneg xs
  omega

theorem selection_perm (xs ys:List Int) (count total:Int) (hp:xs.Perm ys) (h:Selection xs count total) : Selection ys count total := by
  rcases Basket.permutation_iso xs ys hp with ⟨f,g,hlen,hf,hg⟩
  rcases h with ⟨s,hb,hc,ht⟩
  have hinj:Set.InjOn f s := by
    intro i hi j hj he
    have h1:=(hf i (hb i hi)).2.1
    have h2:=(hf j (hb j hj)).2.1
    rw[he] at h1
    exact h1.symm.trans h2
  refine ⟨s.image f,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_image.mp hj with ⟨i,hi,rfl⟩
    exact (hf i (hb i hi)).1
  · rw[Finset.card_image_of_injOn hinj];exact hc
  · rw[Finset.sum_image hinj]
    calc
      _=∑i∈s,Znth i xs 0 := Finset.sum_congr rfl (fun i hi=>(hf i (hb i hi)).2.2)
      _=total := ht

theorem decreasing_indices (xs:List Int) (hd:decreasing xs) : mono_noninc xs := by
  induction xs with
  | nil => exact mono_noninc_nil
  | cons x xs ih =>
    apply (mono_noninc_cons x xs).mpr
    exact ⟨Forall.iff_forall_mem.mpr (fun y hy=>decreasing_aux_head_ge_all_In xs x y hd hy),ih (decreasing_aux_tail_decreasing xs x hd)⟩

theorem selection_le_prefix (xs:List Int) (count total:Int) (hd:decreasing xs) (h:Selection xs count total) :
    total≤(sublist 0 count xs).foldr (·+·) 0 := by
  have hc:=selection_bounds xs count total h
  rcases h with ⟨s,hb,hcard,ht⟩
  have hm:=decreasing_indices xs hd
  have hh:=Basket.interval_sum_lower s (fun i=>-Znth i xs 0) 0 (Zlength xs) hb (fun a b ha hab hb=>by dsimp only;have :=hm a b ha hab hb;omega)
  rw[Int.zero_add,hcard,Finset.sum_neg_distrib,Finset.sum_neg_distrib,ht] at hh
  rw[prefix_sum xs count hc]
  omega

theorem prefix_selection (xs:List Int) (count:Int) (hc:0≤count ∧ count≤Zlength xs) :
    Selection xs count ((sublist 0 count xs).foldr (·+·) 0) := by
  refine ⟨Finset.Ico 0 count,?_,?_,(prefix_sum xs count hc).symm⟩
  · intro i hi;have :=Finset.mem_Ico.mp hi;omega
  · rw[Int.card_Ico];omega

theorem score_selection (f cuts:List Int) (score:Int) (hs:FishingScore f cuts score) :
    Selection (FishingGains f) (Zlength cuts-2) score := by
  obtain ⟨mid,rfl,hp,hb,he⟩:=cuts_decompose f cuts score hs
  have hn:1≤Zlength f := by
    have hmono:=hs.2.2.2.1
    have hh:=hmono 0 (Zlength (0::(mid++[Zlength f]))-1) (by omega) (by rw[Zlength_cons,Zlength_app,Zlength_cons,Zlength_nil];have :=Zlength_nonneg mid;omega) (by omega)
    rw[hs.2.1,hs.2.2.1] at hh
    omega
  have hnodd:mid.Nodup := hp.imp (fun h=>ne_of_lt h)
  have hinj:Function.Injective (fun i:Int=>i-1) := fun a b h=>by dsimp only at h;omega
  refine ⟨mid.toFinset.image (fun i=>i-1),?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hi
    have hh:=hb x (List.mem_toFinset.mp hx)
    rw[gains_length f hn];omega
  · rw[Finset.card_image_of_injective _ hinj,List.toFinset_card_of_nodup hnodd,Zlength_cons,Zlength_app,Zlength_cons,Zlength_nil]
    change (mid.length:Int)=(mid.length:Int)+1+1-2
    omega
  · rw[Finset.sum_image (fun a _ b _ h=>hinj h),he,mapped_finset_sum mid _ hnodd]
    apply Finset.sum_congr rfl
    intro i hi
    have hh:=hb i (List.mem_toFinset.mp hi)
    rw[gains_read f (i-1) (by omega),Int.sub_add_cancel]

theorem selection_score (f:List Int) (count total:Int) (hn:1≤Zlength f)
    (h:Selection (FishingGains f) count total) :
    ∃cuts,FishingScore f cuts total ∧ Zlength cuts=count+2 := by
  rcases h with ⟨s,hb,hc,ht⟩
  let t:=s.image (fun i:Int=>i+1)
  let mid:=t.sort (·≤·)
  have hinj:Function.Injective (fun i:Int=>i+1) := fun a b h=>by dsimp only at h;omega
  have hbound:∀i,i∈mid→1≤i ∧ i<Zlength f := by
    intro i hi
    have hh:i∈t := (Finset.mem_sort (·≤·)).mp hi
    rcases Finset.mem_image.mp hh with ⟨j,hj,rfl⟩
    have hh:=hb j hj
    rw[gains_length f hn] at hh
    omega
  have hmono:mid.Pairwise (·<·) := Finset.sort_sorted_lt t
  have hlen:Zlength mid=count := by
    change (List.length (t.sort (·≤·)):Int)=count
    rw[Finset.length_sort]
    dsimp only[t]
    rw[Finset.card_image_of_injective _ hinj]
    exact hc
  have hsum:(mid.map (SuffixGain f)).foldr (·+·) 0=total := by
    rw[mapped_finset_sum mid _ (Finset.sort_nodup t (·≤·))]
    change (∑i∈(t.sort (·≤·)).toFinset,SuffixGain f i)=total
    rw[Finset.sort_toFinset]
    dsimp only[t]
    rw[Finset.sum_image (fun a _ b _ h=>hinj h)]
    calc
      _=∑j∈s,Znth j (FishingGains f) 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hh:=hb j hj
        rw[gains_length f hn] at hh
        exact (gains_read f j hh).symm
      _=total := ht
  refine ⟨0::(mid++[Zlength f]),?_,?_⟩
  · rw[←hsum]
    exact cuts_construct f mid (by omega) hmono hbound
  · rw[Zlength_cons,Zlength_app,Zlength_cons,Zlength_nil,hlen];omega

theorem result_spec (k out:Int) (f gains:List Int) (hn:2≤Zlength f) (hk:1≤k)
    (hp:PreparedGains f gains) (hr:FishingSearchResult k f gains out) : Spec k f out := by
  have hlen:Zlength gains=Zlength f-1 := (congrArg (fun n:Nat=>(n:Int)) hp.1.length_eq).symm.trans (gains_length f (by omega))
  rcases hr with ⟨ho,hnone⟩|⟨ho,hwin,hsmall⟩
  · left
    refine ⟨ho,?_⟩
    intro cuts score ⟨hs,hk'⟩
    have hsel:=selection_perm _ _ _ _ hp.1 (score_selection f cuts score hs)
    have hb:=selection_bounds gains _ _ hsel
    have hu:=selection_le_prefix gains _ _ hp.2 hsel
    have hl:=hnone _ hb
    omega
  · right
    have hcount:0≤out-1 ∧ out-1≤Zlength gains := by omega
    have hsel:=selection_perm _ _ _ _ hp.1.symm (prefix_selection gains (out-1) hcount)
    obtain ⟨cuts,hs,hl⟩:=selection_score f _ _ (by omega) hsel
    refine ⟨⟨cuts,_,hs,hwin,by omega⟩,?_⟩
    intro cuts' score hs' hk'
    by_contra hbad
    have hsel':=selection_perm _ _ _ _ hp.1 (score_selection f cuts' score hs')
    have hb:=selection_bounds gains _ _ hsel'
    have hu:=selection_le_prefix gains _ _ hp.2 hsel'
    have hl:=hsmall (Zlength cuts'-2) (by omega)
    omega

theorem suffix_step (f:List Int) (i:Int) (hi:0≤i ∧ i<Zlength f) :
    SuffixGain f i=FishingValue (Znth i f 0)+SuffixGain f (i+1) := by
  rw[suffix_as_block f i ⟨hi.1,by omega⟩,suffix_as_block f (i+1) (by omega)]
  unfold BlockSum
  rw[SumLib.sum_Z_range_cons i (Zlength f) _ hi.2,Znth_indep f i 48 0 hi]

theorem suffix_bounds (f:List Int) (i:Int) (hi:0≤i ∧ i≤Zlength f) :
    -(Zlength f-i)≤SuffixGain f i ∧ SuffixGain f i≤Zlength f-i := by
  rw[suffix_as_block f i hi]
  unfold BlockSum
  rw[range_finset_sum]
  have hc:((Finset.Ico i (Zlength f)).card:Int)=Zlength f-i := by rw[Int.card_Ico];omega
  have hl:=Finset.sum_le_sum (s:=Finset.Ico i (Zlength f)) (f:=fun _=> (-1:Int)) (g:=fun j=>FishingValue (Znth j f 48)) (fun j _=>(value_bounds _).1)
  have hu:=Finset.sum_le_sum (s:=Finset.Ico i (Zlength f)) (f:=fun j=>FishingValue (Znth j f 48)) (g:=fun _=> (1:Int)) (fun j _=>(value_bounds _).2)
  rw[Finset.sum_const,nsmul_eq_mul,hc] at hl hu
  constructor <;> nlinarith

theorem suffix_last (f:List Int) (hn:1≤Zlength f) : SuffixGain f (Zlength f-1)=FishingValue (Znth (Zlength f-1) f 0) := by
  rw[suffix_step f (Zlength f-1) (by omega),Int.sub_add_cancel,suffix_end,Int.add_zero]

theorem build_initial (f:List Int) (hn:1≤Zlength f) : GainBuildState f (Zlength f-1) [] (FishingValue (Znth (Zlength f-1) f 0)) := by
  constructor
  · exact (Zsublist_nil (FishingGains f) _ _ (le_refl _)).symm
  · exact (suffix_last f hn).symm

theorem build_step (f built:List Int) (i current:Int) (hi:0≤i ∧ i<Zlength f-1) (hs:GainBuildState f (i+1) built current) :
    GainBuildState f i (current::built) (current+FishingValue (Znth i f 0)) := by
  rcases hs with ⟨hbuilt,hcur⟩
  constructor
  · rw[sublist_split i (Zlength f-1) (i+1) (FishingGains f) (by omega) ⟨by omega,by rw[gains_length f (by omega)]⟩,
      sublist_single 0 i (FishingGains f) (by rw[gains_length f (by omega)];exact hi),gains_read f i hi,←hcur,←hbuilt]
    rfl
  · rw[suffix_step f i (by omega),hcur];ring

theorem build_done (f built:List Int) (current:Int) (hn:1≤Zlength f) (hs:GainBuildState f 0 built current) : built=FishingGains f := by
  rw[hs.1]
  exact sublist_self _ _ (gains_length f hn).symm

theorem gains_bounds (f:List Int) (i:Int) (hi:0≤i ∧ i<Zlength f-1) :
    -Zlength f≤Znth i (FishingGains f) 0 ∧ Znth i (FishingGains f) 0≤Zlength f := by
  rw[gains_read f i hi]
  have hh:=suffix_bounds f (i+1) (by omega)
  omega

theorem prefix_step (g:List Int) (i:Int) (hi:0≤i ∧ i<Zlength g) :
    (sublist 0 (i+1) g).foldr (·+·) 0=(sublist 0 i g).foldr (·+·) 0+Znth i g 0 := by
  have h1:=SumLib.list_sum_sublist_as_Z_range_sum g 0 i ⟨by omega,hi.1⟩ (by omega)
  have h2:=SumLib.list_sum_sublist_as_Z_range_sum g 0 (i+1) (by omega) (by omega)
  change (sublist 0 i g).foldr (·+·) 0=_ at h1
  change (sublist 0 (i+1) g).foldr (·+·) 0=_ at h2
  rw[h2,h1]
  exact SumLib.sum_Z_range_extend_right 0 i _ hi.1

theorem search_initial (k:Int) (g:List Int) (hk:1≤k) : GainSearchState k g 0 0 := by
  refine ⟨rfl,?_⟩
  intro count hc
  have he:count=0 := by omega
  subst count
  change 0<k
  omega

theorem search_step (k i cur:Int) (g:List Int) (hi:0≤i ∧ i<Zlength g)
    (hs:GainSearchState k g i cur) (hnext:cur+Znth i g 0<k) : GainSearchState k g (i+1) (cur+Znth i g 0) := by
  have he:(sublist 0 (i+1) g).foldr (·+·) 0=cur+Znth i g 0 := by rw[prefix_step g i hi,←hs.1]
  refine ⟨he.symm,?_⟩
  intro count hc
  by_cases hx:count=i+1
  · rw[hx,he];exact hnext
  · exact hs.2 count (by omega)

theorem prefix_bounds (g:List Int) (n count:Int) (hc:0≤count ∧ count≤Zlength g)
    (hb:∀i,0≤i ∧ i<Zlength g→-n≤Znth i g 0 ∧ Znth i g 0≤n) :
    -n*count≤(sublist 0 count g).foldr (·+·) 0 ∧ (sublist 0 count g).foldr (·+·) 0≤n*count := by
  rw[prefix_sum g count hc]
  have hcard:((Finset.Ico 0 count).card:Int)=count := by rw[Int.card_Ico];omega
  have hl:=Finset.sum_le_sum (s:=Finset.Ico 0 count) (f:=fun _=> -n) (g:=fun i=>Znth i g 0) (fun i hi=>by have :=Finset.mem_Ico.mp hi;exact (hb i (by omega)).1)
  have hu:=Finset.sum_le_sum (s:=Finset.Ico 0 count) (f:=fun i=>Znth i g 0) (g:=fun _=>n) (fun i hi=>by have :=Finset.mem_Ico.mp hi;exact (hb i (by omega)).2)
  rw[Finset.sum_const,nsmul_eq_mul,hcard] at hl hu
  constructor <;> nlinarith

theorem next_bounds (g:List Int) (k n i cur:Int) (hn:0≤n ∧ n≤200000) (hlen:Zlength g=n-1)
    (hi:0≤i ∧ i<Zlength g) (hs:GainSearchState k g i cur)
    (hb:∀j,0≤j ∧ j<Zlength g→-n≤Znth j g 0 ∧ Znth j g 0≤n) :
    -40000000000≤cur+Znth i g 0 ∧ cur+Znth i g 0≤40000000000 := by
  have he:(sublist 0 (i+1) g).foldr (·+·) 0=cur+Znth i g 0 := by rw[prefix_step g i hi,←hs.1]
  have hh:=prefix_bounds g n (i+1) (by omega) hb
  rw[he] at hh
  have hu:n*(i+1)≤40000000000 := by nlinarith [mul_nonneg hn.1 (show 0≤200000-(i+1) by omega)]
  constructor <;> nlinarith

theorem search_success (f g:List Int) (k i cur:Int) (hlen:Zlength g=Zlength f-1)
    (hi:0≤i ∧ i<Zlength g) (hs:GainSearchState k g i cur) (hw:k≤cur+Znth i g 0) : FishingSearchResult k f g (i+2) := by
  right
  refine ⟨⟨by omega,by omega⟩,?_,?_⟩
  · rw[show i+2-1=i+1 by omega,prefix_step g i hi,←hs.1];exact hw
  · intro count hc;exact hs.2 count (by omega)

theorem search_exhausted (f g:List Int) (k cur:Int) (hs:GainSearchState k g (Zlength g) cur) : FishingSearchResult k f g (-1) :=
  Or.inl ⟨rfl,hs.2⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
