import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import AUXLib.MonotonicList
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib
open AUXLib MaxMinLib

def Zmap_range {A : Type} (f : Int → A) (n : Int) : List A := (SumLib.Zrange 0 n).map f
def DivisionValue (a cuts : List Int) (value : Int) : Prop :=
  2≤Zlength cuts ∧ Znth 0 cuts 0=0 ∧ Znth (Zlength cuts-1) cuts 0=Zlength a ∧ mono_inc cuts ∧
  value=sum (Zmap_range (fun i=>(i+1)*sum (sublist (Znth i cuts 0) (Znth (i+1) cuts 0) a)) (Zlength cuts-1))
def Pre (a : List Int) : Prop := (1≤Zlength a ∧ Zlength a≤100000) ∧ Forall (fun x=> -100000000≤x ∧ x≤100000000) a
def Spec (a : List Int) (out : Int) : Prop := max_value_of_subset (·≤·) (fun c:List Int×Int=>DivisionValue a c.1 c.2) Prod.snd out
def SuffixSum (a : List Int) (lo : Int) : Int := sum (sublist lo (Zlength a) a)
def SuffixContribution (a : List Int) (i : Int) : Int := if i=0 then SuffixSum a 0 else max 0 (SuffixSum a i)
def SuffixContributionSum (a : List Int) (lo value : Int) : Prop :=
  (0≤lo ∧ lo≤Zlength a) ∧ value=sum ((SumLib.Zrange lo (Zlength a)).map (SuffixContribution a))

theorem map_range_sum (f : Int → Int) (lo hi : Int) : sum ((SumLib.Zrange lo hi).map f)=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f := by
  rw[SumLib.sum_range_unfold]
  generalize SumLib.Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih => change f x+sum (xs.map f)=f x+_;rw[ih]
theorem suffix_range (a : List Int) (lo : Int) (hl:0≤lo ∧ lo≤Zlength a) : SuffixSum a lo=SumLib.sum (fun i:Int=>lo≤i ∧ i<Zlength a) (fun i=>Znth i a 0) :=
  SumLib.list_sum_sublist_as_Z_range_sum a lo (Zlength a) hl (le_refl _)
theorem suffix_end (a : List Int) : SuffixSum a (Zlength a)=0 := by
  rw[suffix_range a _ ⟨Zlength_nonneg a,le_refl _⟩,SumLib.sum_Z_range_empty _ _ _ (le_refl _)]
theorem suffix_step (a : List Int) (i : Int) (hi:0≤i ∧ i<Zlength a) : SuffixSum a i=Znth i a 0+SuffixSum a (i+1) := by
  rw[suffix_range a i (by omega),suffix_range a (i+1) (by omega),SumLib.sum_Z_range_cons i (Zlength a) _ hi.2]
theorem contribution_end (a : List Int) : SuffixContributionSum a (Zlength a) 0 := by
  refine ⟨⟨Zlength_nonneg a,le_refl _⟩,?_⟩
  rw[map_range_sum,SumLib.sum_Z_range_empty _ _ _ (le_refl _)]
theorem contribution_step (a : List Int) (i ans : Int) (hi:0≤i ∧ i<Zlength a) (h:SuffixContributionSum a (i+1) ans) :
    SuffixContributionSum a i (ans+SuffixContribution a i) := by
  refine ⟨by omega,?_⟩
  rw[map_range_sum,SumLib.sum_Z_range_cons i (Zlength a) _ hi.2,←map_range_sum,←h.2]
  omega
theorem suffix_split (a : List Int) (lo hi : Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength a) : SuffixSum a lo=sum (sublist lo hi a)+SuffixSum a hi := by
  rw[suffix_range a lo (by omega),suffix_range a hi (by omega),SumLib.list_sum_sublist_as_Z_range_sum a lo hi hl hh]
  exact SumLib.sum_Z_range_split lo hi (Zlength a) _ ⟨hl.2,hh⟩
theorem telescope_nat (n : Nat) (f : Int → Int) :
    SumLib.sum (fun i:Int=>0≤i ∧ i<(n:Int)) (fun i=>(i+1)*(f i-f (i+1))) =
    SumLib.sum (fun i:Int=>0≤i ∧ i<(n:Int)) f-(n:Int)*f n := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, SumLib.sum_range_unfold, SumLib.Zrange, Int.sub_self, Int.toNat_zero, SumLib.Zrange_aux, List.foldr_nil, Int.zero_mul, Int.sub_zero]
  | succ n ih =>
    rw[show (n.succ:Int)=(n:Int)+1 by omega,SumLib.sum_Z_range_extend_right 0 n _ (by omega),SumLib.sum_Z_range_extend_right 0 n _ (by omega),ih]
    ring
theorem telescope (n : Int) (f : Int → Int) (hn:0≤n) :
    SumLib.sum (fun i:Int=>0≤i ∧ i<n) (fun i=>(i+1)*(f i-f (i+1)))=SumLib.sum (fun i:Int=>0≤i ∧ i<n) f-n*f n := by
  have h:=telescope_nat n.toNat f
  rw[Int.toNat_of_nonneg hn] at h;exact h

theorem cuts_bounds (cuts : List Int) (n : Int) (hl:2≤Zlength cuts) (hf:Znth 0 cuts 0=0) (he:Znth (Zlength cuts-1) cuts 0=n) (hm:mono_inc cuts)
    (j : Int) (hj:0≤j ∧ j<Zlength cuts) : 0≤Znth j cuts 0 ∧ Znth j cuts 0≤n := by
  have hn:=hm 0 (Zlength cuts-1) (by omega) (by omega) (by omega)
  by_cases hj0:j=0
  · subst j;rw[hf];omega
  · by_cases hjn:j=Zlength cuts-1
    · rw[hjn,he];omega
    · have hlo:=hm 0 j (by omega) (by omega) hj.2
      have hhi:=hm j (Zlength cuts-1) hj.1 (by omega) (by omega)
      omega
theorem division_identity (a cuts : List Int) (value : Int) (h:DivisionValue a cuts value) :
    value=SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength cuts-1) (fun j=>SuffixSum a (Znth j cuts 0)) := by
  rcases h with ⟨hl,hf,he,hm,hv⟩
  rw[hv,Zmap_range,map_range_sum]
  have heq:SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength cuts-1) (fun i=>(i+1)*sum (sublist (Znth i cuts 0) (Znth (i+1) cuts 0) a)) =
      SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength cuts-1) (fun i=>(i+1)*(SuffixSum a (Znth i cuts 0)-SuffixSum a (Znth (i+1) cuts 0))) := by
    apply SumLib.sum_Z_range_ext
    intro i hi
    have hb:=cuts_bounds cuts (Zlength a) hl hf he hm i (by omega)
    have hb':=cuts_bounds cuts (Zlength a) hl hf he hm (i+1) (by omega)
    have hm':=hm i (i+1) hi.1 (by omega) (by omega)
    have hs:=suffix_split a (Znth i cuts 0) (Znth (i+1) cuts 0) (by omega) hb'.2
    congr 1;omega
  rw[heq,telescope _ _ (by omega),he,suffix_end]
  ring

theorem mono_sublist (xs : List Int) (lo hi : Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs) (hm:mono_inc xs) : mono_inc (sublist lo hi xs) := by
  intro i j hi0 hij hj
  have hlen:Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hl hh
  rw[hlen] at hj
  rw[Znth_sublist 0 lo i hi xs hl.1 (by omega),Znth_sublist 0 lo j hi xs hl.1 (by omega)]
  exact hm (i+lo) (j+lo) (by omega) (by omega) (by omega)
theorem indexed_sublist (xs : List Int) (lo hi : Int) (f : Int → Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs) :
    sum ((sublist lo hi xs).map f)=SumLib.sum (fun j:Int=>lo≤j ∧ j<hi) (fun j=>f (Znth j xs 0)) := by
  rw[SumLib.list_sum_map_as_Z_range_sum 0 f]
  have hlen:Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hl hh
  rw[hlen]
  have he:SumLib.sum (fun j:Int=>0≤j ∧ j<hi-lo) (fun j=>f (Znth j (sublist lo hi xs) 0))=
      SumLib.sum (fun j:Int=>0≤j ∧ j<hi-lo) (fun j=>f (Znth (j+lo) xs 0)) := by
    apply SumLib.sum_Z_range_ext;intro j hj;rw[Znth_sublist 0 lo j hi xs hl.1 hj]
  rw[he]
  have hs:=SumLib.sum_Z_range_shift 0 (hi-lo) lo (fun j=>f (Znth j xs 0))
  rw[Int.zero_add,show hi-lo+lo=hi by omega] at hs
  exact hs.symm

theorem sum_max_nonneg (f : Int → Int) (xs : List Int) : 0≤sum (xs.map (fun x=>max 0 (f x))) := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih => change 0≤max 0 (f x)+sum (xs.map (fun x=>max 0 (f x)));have h:=le_max_left 0 (f x);omega

theorem bounded_sum_nat (n : Nat) (lo : Int) (xs : List Int) (f : Int → Int) (hm:mono_inc xs)
    (hb:Forall (fun x=>lo≤x ∧ x<lo+(n:Int)) xs) :
    sum (xs.map f)≤sum ((SumLib.Zrange_aux lo n).map (fun x=>max 0 (f x))) := by
  induction n generalizing lo xs with
  | zero =>
    cases xs with
    | nil => exact le_refl _
    | cons x xs => cases hb with | cons hx ht => omega
  | succ n ih =>
    cases xs with
    | nil => exact sum_max_nonneg f _
    | cons x xs =>
      rcases (mono_inc_cons x xs).mp hm with ⟨hx,ht⟩
      cases hb with
      | cons hxb htb =>
        have tailbounds:Forall (fun y=>lo+1≤y ∧ y<lo+1+(n:Int)) xs := by
          apply Forall.iff_forall_mem.mpr;intro y hy
          have h1:=Forall.iff_forall_mem.mp hx y hy
          have h2:=Forall.iff_forall_mem.mp htb y hy
          omega
        by_cases he:x=lo
        · subst x
          have hh:=ih (lo+1) xs ht tailbounds
          change f lo+sum (xs.map f)≤max 0 (f lo)+sum ((SumLib.Zrange_aux (lo+1) n).map (fun x=>max 0 (f x)))
          have hle:=le_max_right 0 (f lo);omega
        · have headbounds:lo+1≤x ∧ x<lo+1+(n:Int) := by omega
          have hh:=ih (lo+1) (x::xs) hm (Forall.cons headbounds tailbounds)
          change sum ((x::xs).map f)≤max 0 (f lo)+sum ((SumLib.Zrange_aux (lo+1) n).map (fun x=>max 0 (f x)))
          have hle:=le_max_left 0 (f lo);omega

theorem bounded_sum (lo hi : Int) (xs : List Int) (f : Int → Int) (hr:lo≤hi) (hm:mono_inc xs) (hb:Forall (fun x=>lo≤x ∧ x<hi) xs) :
    sum (xs.map f)≤sum ((SumLib.Zrange lo hi).map (fun x=>max 0 (f x))) := by
  apply bounded_sum_nat (hi-lo).toNat lo xs f hm
  have he:lo+((hi-lo).toNat:Int)=hi := by omega
  rw[he];exact hb

theorem total_form (a : List Int) (ha:1≤Zlength a) : sum ((SumLib.Zrange 0 (Zlength a)).map (SuffixContribution a))=
    SuffixSum a 0+sum ((SumLib.Zrange 1 (Zlength a)).map (fun i=>max 0 (SuffixSum a i))) := by
  rw[map_range_sum,SumLib.sum_Z_range_cons 0 (Zlength a) _ (by omega),map_range_sum]
  have h0:SuffixContribution a 0=SuffixSum a 0 := by rw[SuffixContribution,if_pos rfl]
  rw[h0];congr 1
  apply SumLib.sum_Z_range_ext;intro i hi
  rw[SuffixContribution,if_neg (by omega)]

theorem division_upper (a cuts : List Int) (value : Int) (ha:1≤Zlength a) (h:DivisionValue a cuts value) :
    value≤sum ((SumLib.Zrange 0 (Zlength a)).map (SuffixContribution a)) := by
  have hs:=division_identity a cuts value h
  rcases h with ⟨hl,hf,he,hm,hv⟩
  have hib:Forall (fun x=>1≤x ∧ x<Zlength a) (sublist 1 (Zlength cuts-1) cuts) := by
    apply (Forall_Znth _ 0 _).mpr
    intro j hj
    have hlen:Zlength (sublist 1 (Zlength cuts-1) cuts)=Zlength cuts-2 := by
      have hhigh : Zlength cuts-1≤Zlength cuts := by omega
      have hh : Zlength (sublist 1 (Zlength cuts-1) cuts)=Zlength cuts-1-1 := ListLib.Zlength_sublist 1 (Zlength cuts-1) cuts ⟨by omega,by omega⟩ hhigh
      omega
    rw[hlen] at hj
    rw[Znth_sublist 0 1 j (Zlength cuts-1) cuts (by omega) (by omega)]
    have hlo:=hm 0 (j+1) (by omega) (by omega) (by omega)
    have hhi:=hm (j+1) (Zlength cuts-1) (by omega) (by omega) (by omega)
    omega
  have hb:=bounded_sum 1 (Zlength a) (sublist 1 (Zlength cuts-1) cuts) (SuffixSum a) (by omega)
    (mono_sublist cuts 1 (Zlength cuts-1) (by omega) (by omega) hm) hib
  rw[indexed_sublist cuts 1 (Zlength cuts-1) (SuffixSum a) (by omega) (by omega)] at hb
  rw[hs,SumLib.sum_Z_range_cons 0 (Zlength cuts-1) _ (by omega),hf,total_form a ha]
  exact add_le_add_left hb _

theorem mono_range_aux (n : Nat) (lo : Int) : mono_inc (SumLib.Zrange_aux lo n) := by
  induction n generalizing lo with
  | zero => exact mono_inc_nil
  | succ n ih =>
    apply (mono_inc_cons lo _).mpr
    refine ⟨?_,ih (lo+1)⟩
    apply Forall.iff_forall_mem.mpr;intro x hx
    have hh:=SumLib.In_Zrange_aux_lb n (lo+1) x hx;omega

theorem mono_filter (p : Int → Bool) (xs : List Int) (h:mono_inc xs) : mono_inc (xs.filter p) := by
  induction xs with
  | nil => exact mono_inc_nil
  | cons x xs ih =>
    rcases (mono_inc_cons x xs).mp h with ⟨hx,ht⟩
    by_cases hp:p x=true
    · rw[List.filter_cons,if_pos hp]
      apply (mono_inc_cons x _).mpr
      refine ⟨?_,ih ht⟩
      apply Forall.iff_forall_mem.mpr;intro y hy
      exact hx.mem (List.mem_filter.mp hy).1
    · rw[List.filter_cons,if_neg hp];exact ih ht

theorem mono_snoc (xs : List Int) (x : Int) (hm:mono_inc xs) (hb:Forall (fun y=>y<x) xs) : mono_inc (xs++[x]) := by
  apply (mono_inc_iff_ind _).mpr
  apply (mono_inc_ind_app xs [x]).mpr
  refine ⟨(mono_inc_iff_ind _).mp hm,(mono_inc_iff_ind _).mp (mono_inc_single x),?_⟩
  intro a b ha hb'
  have he:b=x := by simpa only[List.mem_singleton] using hb'
  subst b;exact hb.mem ha

theorem last_snoc (xs : List Int) (x : Int) : Znth (Zlength (xs++[x])-1) (xs++[x]) 0=x := by
  rw[Zlength_app,Zlength_cons,Zlength_nil,show Zlength xs+(0+1)-1=Zlength xs by omega]
  rw[app_Znth2 0 xs [x] (Zlength xs) (le_refl _),Int.sub_self]
  rfl

theorem positive_sum (f : Int → Int) (xs : List Int) :
    sum ((xs.filter (fun x=>decide (0<f x))).map f)=sum (xs.map (fun x=>max 0 (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp:0<f x
    · simp only[List.filter_cons,hp,decide_true,↓reduceIte,List.map_cons]
      change f x+sum ((xs.filter (fun x=>decide (0<f x))).map f)=max 0 (f x)+sum (xs.map (fun x=>max 0 (f x)))
      rw[ih,max_eq_right (by omega)]
    · simp only[List.filter_cons,hp,decide_false,Bool.false_eq_true,↓reduceIte,List.map_cons]
      change sum ((xs.filter (fun x=>decide (0<f x))).map f)=max 0 (f x)+sum (xs.map (fun x=>max 0 (f x)))
      rw[ih,max_eq_left (by omega),Int.zero_add]

theorem optimal_exists (a : List Int) (ha:1≤Zlength a) :
    ∃ cuts,DivisionValue a cuts (sum ((SumLib.Zrange 0 (Zlength a)).map (SuffixContribution a))) := by
  let positive:=(SumLib.Zrange 1 (Zlength a)).filter (fun i=>decide (0<SuffixSum a i))
  let pref:=0::positive
  let cuts:=pref++[Zlength a]
  have hpbound:Forall (fun x=>1≤x ∧ x<Zlength a) positive := by
    apply Forall.iff_forall_mem.mpr;intro x hx
    exact (SumLib.In_Zrange 1 (Zlength a) x).mpr (List.mem_filter.mp hx).1
  have hpm:mono_inc positive := mono_filter _ _ (mono_range_aux _ _)
  have hpm':mono_inc pref := by
    apply (mono_inc_cons 0 positive).mpr
    refine ⟨?_,hpm⟩
    apply Forall.iff_forall_mem.mpr;intro x hx
    have hh:=hpbound.mem hx;omega
  have hpb:Forall (fun x=>x<Zlength a) pref := by
    refine Forall.cons ha ?_
    apply Forall.iff_forall_mem.mpr;intro x hx;exact (hpbound.mem hx).2
  have hm:mono_inc cuts := mono_snoc pref (Zlength a) hpm' hpb
  have hl:2≤Zlength cuts := by
    dsimp only[cuts,pref];rw[Zlength_app,Zlength_cons,Zlength_cons,Zlength_nil]
    have hh:=Zlength_nonneg positive;omega
  have hf:Znth 0 cuts 0=0 := rfl
  have he:Znth (Zlength cuts-1) cuts 0=Zlength a := last_snoc pref _
  let score:=sum (Zmap_range (fun i=>(i+1)*sum (sublist (Znth i cuts 0) (Znth (i+1) cuts 0) a)) (Zlength cuts-1))
  have hd:DivisionValue a cuts score := ⟨hl,hf,he,hm,rfl⟩
  have hs:=division_identity a cuts score hd
  rw[←indexed_sublist cuts 0 (Zlength cuts-1) (SuffixSum a) (by omega) (by omega)] at hs
  have hstart:sublist 0 (Zlength cuts-1) cuts=pref := by
    change sublist 0 (Zlength (pref++[Zlength a])-1) (pref++[Zlength a])=pref
    have hz : Zlength ([Zlength a] : List Int)=1 := rfl
    rw[Zlength_app,hz,show Zlength pref+1-1=Zlength pref by omega]
    exact sublist_app_exact1 pref [Zlength a]
  rw[hstart] at hs
  change score=SuffixSum a 0+sum (positive.map (SuffixSum a)) at hs
  have hpos:sum (positive.map (SuffixSum a))=sum ((SumLib.Zrange 1 (Zlength a)).map (fun i=>max 0 (SuffixSum a i))) := positive_sum _ _
  rw[hpos,←total_form a ha] at hs
  exact ⟨cuts,hs ▸ hd⟩

theorem complete (a : List Int) (out : Int) (hp:Pre a) (h:SuffixContributionSum a 0 out) : Spec a out := by
  rcases optimal_exists a hp.1.1 with ⟨cuts,hc⟩
  refine ⟨(cuts,out),⟨?_,?_⟩,rfl⟩
  · rw[h.2];exact hc
  · intro c hc
    have hh:=division_upper a c.1 c.2 hp.1.1 hc
    change c.2≤out;rw[h.2];exact hh

theorem pre_pointwise (a : List Int) (hl:1≤Zlength a ∧ Zlength a≤100000)
    (h:∀ j,0≤j ∧ j<Zlength a → -100000000≤Znth j a 0 ∧ Znth j a 0≤100000000) : Pre a :=
  ⟨hl,(Forall_Znth _ 0 a).mpr h⟩
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P038_1903C_theofanis_nightmare_lib
