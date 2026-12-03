import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.Finset.Card
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib
open AUXLib
open scoped BigOperators
namespace Fishing
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib (range_finset_sum)
end Fishing

def BiteStep (m:Int) (a b:List Int) : Prop := ∃chosen:List Int,chosen.Nodup ∧ Zlength chosen≤m ∧
  Forall (fun i=>0≤i ∧ i<Zlength a) chosen ∧ Forall (fun i=>0<Znth i a 0) chosen ∧ Zlength b=Zlength a ∧
  ∀i,0≤i ∧ i<Zlength a→Znth i b 0=if chosen.any (fun j=>i==j) then Znth i a 0-1 else Znth i a 0

def Eatable (A B l t m r:Int) : Prop := l≤r ∧ ∃states:List (List Int),
  (1≤Zlength states ∧ Zlength states≤t+1) ∧
  Znth 0 states []=(SumLib.Zrange 0 (r-l+1)).map (fun i=>A+(l+i-1)*B) ∧
  (∀q,0≤q ∧ q<Zlength states-1→BiteStep m (Znth q states []) (Znth (q+1) states [])) ∧
  Forall (fun x=>x=0) (Znth (Zlength states-1) states [])

def QueryAnswer (A B:Int) (q:(Int×Int)×Int) (ans:Int) : Prop :=
  (ans= -1 ∧ ¬Eatable A B q.1.1 q.1.2 q.2 q.1.1) ∨
  (q.1.1≤ans ∧ Eatable A B q.1.1 q.1.2 q.2 ans ∧ ¬Eatable A B q.1.1 q.1.2 q.2 (ans+1))
def Pre (_A _B:Int) (_queries:List ((Int×Int)×Int)) : Prop := True
def Spec (A B:Int) (queries:List ((Int×Int)×Int)) (out:List Int) : Prop :=
  Zlength out=Zlength queries ∧ ∀i,0≤i ∧ i<Zlength queries→QueryAnswer A B (Znth i queries ((0,0),0)) (Znth i out 0)

def Positions (xs:List Int) : Finset Int := Finset.Ico 0 (Zlength xs)
def Positive (xs:List Int) : Finset Int := (Positions xs).filter (fun i=>0<Znth i xs 0)
def Forced (xs:List Int) (t:Int) : Finset Int := (Positive xs).filter (fun i=>Znth i xs 0=t)
def Bounds (xs:List Int) (t:Int) : Prop := Forall (fun x=>0≤x ∧ x≤t) xs

theorem mem_positions (xs:List Int) (i:Int) : i∈Positions xs ↔ 0≤i ∧ i<Zlength xs := Finset.mem_Ico

theorem mem_positive (xs:List Int) (i:Int) : i∈Positive xs ↔ (0≤i ∧ i<Zlength xs) ∧ 0<Znth i xs 0 := by
  simp only[Positive,Finset.mem_filter,mem_positions]

theorem sum_positions (xs:List Int) : sum xs=∑i∈Positions xs,Znth i xs 0 := by
  have hh:=SumLib.list_sum_as_Z_range_sum xs
  rw[Fishing.range_finset_sum] at hh
  exact hh

theorem sum_positive (xs:List Int) (hn:Forall (fun x=>0≤x) xs) : sum xs=∑i∈Positive xs,Znth i xs 0 := by
  rw[sum_positions]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi hnot
  have hb:0≤Znth i xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hn i ((mem_positions xs i).mp hi)
  have hnp:¬0<Znth i xs 0 := by intro h;exact hnot (Finset.mem_filter.mpr ⟨hi,h⟩)
  omega

theorem forced_capacity (xs:List Int) (t m:Int) (ht:0<t) (hm:0≤m) (hb:Bounds xs t) (hs:sum xs≤m*t) :
    ((Forced xs t).card:Int)≤m := by
  have hn:Forall (fun x=>0≤x) xs := Forall.iff_forall_mem.mpr (fun x hx=>(hb.mem hx).1)
  have hsub:Forced xs t⊆Positive xs := Finset.filter_subset _ _
  have hle:(∑i∈Forced xs t,Znth i xs 0)≤∑i∈Positive xs,Znth i xs 0 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro i hi _
    exact le_of_lt ((mem_positive xs i).mp hi).2
  have he:(∑i∈Forced xs t,Znth i xs 0)=((Forced xs t).card:Int)*t := by
    calc
      _=∑_i∈Forced xs t,t := Finset.sum_congr rfl (fun i hi=>(Finset.mem_filter.mp hi).2)
      _=_ := by rw[Finset.sum_const,nsmul_eq_mul]
  rw[he,←sum_positive xs hn] at hle
  nlinarith

theorem choose_step (xs:List Int) (t m:Int) (ht:0<t) (hm:0≤m) (hb:Bounds xs t) (hs:sum xs≤m*t) :
    ∃S:Finset Int,Forced xs t⊆S ∧ S⊆Positive xs ∧ ((S.card:Int)=min m ((Positive xs).card:Int)) := by
  have hc:=forced_capacity xs t m ht hm hb hs
  have hsub:Forced xs t⊆Positive xs := Finset.filter_subset _ _
  have hcard:=Finset.card_le_card hsub
  obtain ⟨S,hf,hp,he⟩:=Finset.exists_subsuperset_card_eq hsub
    (show (Forced xs t).card≤min m.toNat (Positive xs).card by omega)
    (show min m.toNat (Positive xs).card≤(Positive xs).card by omega)
  refine ⟨S,hf,hp,?_⟩
  omega

noncomputable def Updated (xs:List Int) (S:Finset Int) : List Int :=
  List.ofFn (fun i:Fin xs.length=>if (i.val:Int)∈S then Znth i.val xs 0-1 else Znth i.val xs 0)

theorem updated_length (xs:List Int) (S:Finset Int) : Zlength (Updated xs S)=Zlength xs := by
  change ((List.ofFn _).length:Int)=(xs.length:Int)
  rw[List.length_ofFn]

theorem updated_read (xs:List Int) (S:Finset Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) :
    Znth i (Updated xs S) 0=if i∈S then Znth i xs 0-1 else Znth i xs 0 := by
  have hnat:i.toNat<xs.length := by change 0≤i ∧ i<(xs.length:Int) at hi;omega
  unfold Updated Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];exact hnat),List.getElem_ofFn,Option.getD_some]
  simp only[Int.toNat_of_nonneg hi.1,Int.toNat_natCast]

theorem updated_bounds (xs:List Int) (S:Finset Int) (t:Int) (ht:0<t) (hb:Bounds xs t)
    (hf:Forced xs t⊆S) (hs:S⊆Positive xs) : Bounds (Updated xs S) (t-1) := by
  apply (Forall_Znth (fun x=>0≤x ∧ x≤t-1) 0 _).mpr
  intro i hi
  rw[updated_length] at hi
  rw[updated_read xs S i hi]
  have hval:0≤Znth i xs 0 ∧ Znth i xs 0≤t := (Forall_Znth (fun x=>0≤x ∧ x≤t) 0 xs).mp hb i hi
  by_cases hmem:i∈S
  · rw[if_pos hmem]
    have hh:0<Znth i xs 0 := ((mem_positive xs i).mp (hs hmem)).2
    omega
  · rw[if_neg hmem]
    have hne:Znth i xs 0≠t := by
      intro he
      apply hmem
      apply hf
      apply Finset.mem_filter.mpr
      exact ⟨(mem_positive xs i).mpr ⟨hi,by omega⟩,he⟩
    omega

theorem updated_sum (xs:List Int) (S:Finset Int) (hs:S⊆Positions xs) : sum (Updated xs S)=sum xs-(S.card:Int) := by
  rw[sum_positions,sum_positions]
  have he:Positions (Updated xs S)=Positions xs := by unfold Positions;rw[updated_length]
  rw[he]
  have hpoint:∀i,i∈Positions xs→Znth i (Updated xs S) 0=Znth i xs 0-(if i∈S then 1 else 0) := by
    intro i hi
    rw[updated_read xs S i ((mem_positions xs i).mp hi)]
    split_ifs <;> omega
  have hf:(Positions xs).filter (fun i=>i∈S)=S := by
    ext i
    simp only[Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨hs h,h⟩⟩
  rw[Finset.sum_congr rfl hpoint,Finset.sum_sub_distrib,Finset.sum_boole,hf]

theorem positive_sum_bound (xs:List Int) (t:Int) (hb:Bounds xs t) : sum xs≤((Positive xs).card:Int)*t := by
  have hn:Forall (fun x=>0≤x) xs := Forall.iff_forall_mem.mpr (fun x hx=>(hb.mem hx).1)
  rw[sum_positive xs hn]
  calc
    _≤∑_i∈Positive xs,t := by
      apply Finset.sum_le_sum
      intro i hi
      exact ((Forall_Znth (fun x=>0≤x ∧ x≤t) 0 xs).mp hb i ((mem_positive xs i).mp hi).1).2
    _=_ := by rw[Finset.sum_const,nsmul_eq_mul]

theorem updated_budget (xs:List Int) (S:Finset Int) (t m:Int) (ht:0<t) (hm:0≤m) (hb:Bounds xs t)
    (hbudget:sum xs≤m*t) (hs:S⊆Positive xs) (hc:(S.card:Int)=min m ((Positive xs).card:Int)) :
    sum (Updated xs S)≤m*(t-1) := by
  have hsub:S⊆Positions xs := fun i hi=>Finset.mem_of_mem_filter i (hs hi)
  rw[updated_sum xs S hsub]
  by_cases hlarge:m≤((Positive xs).card:Int)
  · rw[min_eq_left hlarge] at hc
    nlinarith
  · rw[min_eq_right (by omega)] at hc
    have hp:=positive_sum_bound xs t hb
    have hmul:((Positive xs).card:Int)*(t-1)≤m*(t-1) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith

theorem updated_step (xs:List Int) (S:Finset Int) (m:Int) (hs:S⊆Positive xs) (hc:(S.card:Int)≤m) : BiteStep m xs (Updated xs S) := by
  refine ⟨S.toList,S.nodup_toList,?_,?_,?_,updated_length xs S,?_⟩
  · change (S.toList.length:Int)≤m
    rw[Finset.length_toList]
    exact hc
  · apply Forall.iff_forall_mem.mpr
    intro i hi
    exact ((mem_positive xs i).mp (hs (Finset.mem_toList.mp hi))).1
  · apply Forall.iff_forall_mem.mpr
    intro i hi
    exact ((mem_positive xs i).mp (hs (Finset.mem_toList.mp hi))).2
  · intro i hi
    rw[updated_read xs S i hi]
    have he:S.toList.any (fun j=>i==j)=true ↔ i∈S := by
      simp only[List.any_eq_true,Finset.mem_toList,beq_iff_eq]
      exact ⟨fun ⟨j,hj,he⟩=>he ▸ hj,fun h=>⟨i,h,rfl⟩⟩
    by_cases hm:i∈S
    · rw[if_pos hm,if_pos (he.mpr hm)]
    · rw[if_neg hm,if_neg (fun h=>hm (he.mp h))]

theorem one_step (xs:List Int) (t m:Int) (ht:0<t) (hm:0≤m) (hb:Bounds xs t) (hs:sum xs≤m*t) :
    ∃ys,BiteStep m xs ys ∧ Bounds ys (t-1) ∧ sum ys≤m*(t-1) := by
  obtain ⟨S,hf,hp,hc⟩:=choose_step xs t m ht hm hb hs
  refine ⟨Updated xs S,updated_step xs S m hp (by rw[hc];exact min_le_left _ _),updated_bounds xs S t ht hb hf hp,updated_budget xs S t m ht hm hb hs hp hc⟩

def Schedule (m:Int) (xs:List Int) (moves:Int) : Prop := ∃states:List (List Int),
  Zlength states=moves+1 ∧ Znth 0 states []=xs ∧
  (∀q,0≤q ∧ q<moves→BiteStep m (Znth q states []) (Znth (q+1) states [])) ∧
  Forall (fun x=>x=0) (Znth moves states [])

theorem step_length (m:Int) (xs ys:List Int) (hs:BiteStep m xs ys) : Zlength ys=Zlength xs := hs.choose_spec.2.2.2.2.1

theorem step_sum (m:Int) (xs ys:List Int) (hs:BiteStep m xs ys) : sum xs≤sum ys+m := by
  obtain ⟨chosen,hnd,hcap,hpos,hval,hlen,hread⟩:=hs
  have he:ys=Updated xs chosen.toFinset := by
    apply (ListLib.list_eq_ext ys (Updated xs chosen.toFinset) 0).mpr
    refine ⟨by change Zlength ys=Zlength (Updated xs chosen.toFinset);rw[updated_length];exact hlen,?_⟩
    intro i hi
    have hb:0≤i ∧ i<Zlength xs := by change 0≤i ∧ i<Zlength ys at hi;omega
    change Znth i ys 0=Znth i (Updated xs chosen.toFinset) 0
    rw[hread i hb,updated_read xs chosen.toFinset i hb]
    have hm:chosen.any (fun j=>i==j)=true ↔ i∈chosen.toFinset := by
      simp only[List.any_eq_true,List.mem_toFinset,beq_iff_eq]
      exact ⟨fun ⟨j,hj,he⟩=>he ▸ hj,fun h=>⟨i,h,rfl⟩⟩
    by_cases h:i∈chosen.toFinset
    · rw[if_pos h,if_pos (hm.mpr h)]
    · rw[if_neg h,if_neg (fun hh=>h (hm.mp hh))]
  have hsub:chosen.toFinset⊆Positions xs := by
    intro i hi
    exact (mem_positions xs i).mpr (hpos.mem (List.mem_toFinset.mp hi))
  rw[he,updated_sum xs chosen.toFinset hsub,List.toFinset_card_of_nodup hnd]
  change (chosen.length:Int)≤m at hcap
  omega

theorem step_coordinate (m:Int) (xs ys:List Int) (hs:BiteStep m xs ys) (i:Int) (hi:0≤i ∧ i<Zlength xs) : Znth i xs 0≤Znth i ys 0+1 := by
  obtain ⟨chosen,hnd,hcap,hpos,hval,hlen,hread⟩:=hs
  rw[hread i hi]
  split_ifs <;> omega

theorem zero_sum (xs:List Int) (hz:Forall (fun x=>x=0) xs) : sum xs=0 := by
  induction hz with
  | nil => rfl
  | @cons x xs hx ht ih => change x+sum xs=0;rw[hx,ih];rfl

theorem schedule_zero (m:Int) (xs:List Int) (hz:Forall (fun x=>x=0) xs) : Schedule m xs 0 :=
  ⟨[xs],rfl,rfl,fun i hi=>False.elim (by omega),hz⟩

theorem schedule_zero_uniform (m:Int) (xs:List Int) (ht:Schedule m xs 0) : Forall (fun x=>x=0) xs := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  rw[hstart] at hend
  exact hend

theorem schedule_cons (m:Int) (xs ys:List Int) (moves:Int) (hm:BiteStep m xs ys)
    (hn:0≤moves) (ht:Schedule m ys moves) : Schedule m xs (moves+1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  refine ⟨xs::states,?_,rfl,?_,?_⟩
  · rw[Zlength_cons,hlen]
  · intro i hi
    by_cases hz:i=0
    · subst i
      rw[Znth0_cons,Znth_cons [] (0+1) xs states (by omega)]
      change BiteStep m xs (Znth 0 states [])
      rw[hstart]
      exact hm
    · rw[Znth_cons [] i xs states (by omega),Znth_cons [] (i+1) xs states (by omega),Int.add_sub_cancel]
      have hh:=hsteps (i-1) (by omega)
      rw[Int.sub_add_cancel] at hh
      exact hh
  · rw[Znth_cons [] (moves+1) xs states (by omega),Int.add_sub_cancel]
    exact hend

theorem schedule_uncons (m:Int) (xs:List Int) (moves:Int) (hm:0<moves) (ht:Schedule m xs moves) :
    ∃ys,BiteStep m xs ys ∧ Schedule m ys (moves-1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  cases states with
  | nil => change (0:Int)=moves+1 at hlen;omega
  | cons first rest =>
    rw[Znth0_cons] at hstart
    subst first
    have hfirst:=hsteps 0 (by omega)
    rw[Znth0_cons,Znth_cons [] (0+1) xs rest (by omega)] at hfirst
    change BiteStep m xs (Znth 0 rest []) at hfirst
    refine ⟨Znth 0 rest [],hfirst,rest,?_,rfl,?_,?_⟩
    · rw[Zlength_cons] at hlen
      omega
    · intro i hi
      have hh:=hsteps (i+1) (by omega)
      rw[Znth_cons [] (i+1) xs rest (by omega),Znth_cons [] (i+1+1) xs rest (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh
    · rw[Znth_cons [] moves xs rest hm] at hend
      exact hend


theorem schedule_exists (m t:Int) (xs:List Int) (hm:0≤m) (ht:0≤t) (hb:Bounds xs t) (hs:sum xs≤m*t) : Schedule m xs t := by
  have aux:∀n:Nat,∀xs:List Int,Bounds xs n→sum xs≤m*n→Schedule m xs n := by
    intro n
    induction n with
    | zero =>
      intro ys hb hs
      exact schedule_zero m ys (Forall.iff_forall_mem.mpr (fun x hx=>by have hh:=hb.mem hx;omega))
    | succ n ih =>
      intro ys hb hs
      obtain ⟨zs,hstep,hbounds,hsum⟩:=one_step ys n.succ m (by omega) hm hb hs
      rw[show (n.succ:Int)-1=(n:Int) by omega] at hbounds hsum
      have hh:=schedule_cons m ys zs n hstep (by omega) (ih zs hbounds hsum)
      simpa only[Int.natCast_add,Int.natCast_one] using hh
  have hh:=aux t.toNat xs (by rw[Int.toNat_of_nonneg ht];exact hb) (by rw[Int.toNat_of_nonneg ht];exact hs)
  rw[Int.toNat_of_nonneg ht] at hh
  exact hh

theorem schedule_resources (m moves:Int) (xs:List Int) (hn:0≤moves) (ht:Schedule m xs moves) :
    sum xs≤m*moves ∧ ∀i,0≤i ∧ i<Zlength xs→Znth i xs 0≤moves := by
  have aux:∀n:Nat,∀xs:List Int,Schedule m xs n→sum xs≤m*n ∧ ∀i,0≤i ∧ i<Zlength xs→Znth i xs 0≤n := by
    intro n
    induction n with
    | zero =>
      intro ys ht
      have hz:=schedule_zero_uniform m ys ht
      refine ⟨by rw[zero_sum ys hz];omega,?_⟩
      intro i hi
      have hh:Znth i ys 0=0 := (Forall_Znth (fun x=>x=0) 0 ys).mp hz i hi
      omega
    | succ n ih =>
      intro ys ht
      obtain ⟨zs,hstep,hrest⟩:=schedule_uncons m ys n.succ (by omega) ht
      rw[show (n.succ:Int)-1=(n:Int) by omega] at hrest
      have hh:=ih zs hrest
      have hs:=step_sum m ys zs hstep
      have hl:=step_length m ys zs hstep
      refine ⟨by rw[Int.natCast_add,Int.natCast_one];nlinarith,?_⟩
      intro i hi
      have hcoord:=step_coordinate m ys zs hstep i hi
      have hnext:=hh.2 i (by omega)
      omega
  have hh:=aux moves.toNat xs (by rw[Int.toNat_of_nonneg hn];exact ht)
  rw[Int.toNat_of_nonneg hn] at hh
  exact hh

def Segment (A B l r:Int) : List Int := (SumLib.Zrange 0 (r-l+1)).map (fun i=>A+(l+i-1)*B)

theorem eatable_resources (A B l t m r:Int) (hm:0≤m) (he:Eatable A B l t m r) :
    sum (Segment A B l r)≤m*t ∧ ∀i,0≤i ∧ i<Zlength (Segment A B l r)→Znth i (Segment A B l r) 0≤t := by
  obtain ⟨hlr,states,hlen,hstart,hsteps,hend⟩:=he
  have ht:Schedule m (Segment A B l r) (Zlength states-1) := ⟨states,by omega,hstart,hsteps,hend⟩
  have hh:=schedule_resources m (Zlength states-1) (Segment A B l r) (by omega) ht
  have hmul:m*(Zlength states-1)≤m*t := mul_le_mul_of_nonneg_left (by omega) hm
  exact ⟨hh.1.trans hmul,fun i hi=>(hh.2 i hi).trans (by omega)⟩

theorem resources_eatable (A B l t m r:Int) (hlr:l≤r) (hm:0≤m) (ht:0≤t)
    (hb:Bounds (Segment A B l r) t) (hs:sum (Segment A B l r)≤m*t) : Eatable A B l t m r := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=schedule_exists m t (Segment A B l r) hm ht hb hs
  refine ⟨hlr,states,by omega,hstart,?_,?_⟩
  · intro q hq
    exact hsteps q (by omega)
  · rw[show Zlength states-1=t by omega]
    exact hend

theorem range_aux_length (lo:Int) (n:Nat) : (SumLib.Zrange_aux lo n).length=n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => rw[SumLib.Zrange_aux,List.length_cons,ih]

theorem range_aux_read (lo:Int) (n:Nat) (i:Int) (hi:0≤i ∧ i<(n:Int)) : Znth i (SumLib.Zrange_aux lo n) 0=lo+i := by
  induction n generalizing lo i with
  | zero => omega
  | succ n ih =>
    rw[SumLib.Zrange_aux]
    by_cases hz:i=0
    · subst i;rw[Znth0_cons,Int.add_zero]
    · rw[Znth_cons 0 i lo (SumLib.Zrange_aux (lo+1) n) (by omega),ih (lo+1) (i-1) (by omega)]
      omega

theorem segment_length (A B l r:Int) (hlr:l≤r) : Zlength (Segment A B l r)=r-l+1 := by
  unfold Segment SumLib.Zrange
  rw[Int.sub_zero]
  change (((SumLib.Zrange_aux 0 (r-l+1).toNat).map (fun i=>A+(l+i-1)*B)).length:Int)=r-l+1
  rw[List.length_map,range_aux_length,Int.toNat_of_nonneg (by omega)]

theorem segment_read (A B l r i:Int) (hi:0≤i ∧ i<r-l+1) : Znth i (Segment A B l r) 0=A+(l+i-1)*B := by
  have hlen:Zlength (SumLib.Zrange 0 (r-l+1))=r-l+1 := by
    change ((SumLib.Zrange_aux 0 (r-l+1-0).toNat).length:Int)=r-l+1
    rw[range_aux_length,Int.sub_zero,Int.toNat_of_nonneg (by omega)]
  have hh:Znth i (Segment A B l r) 0=A+(l+Znth i (SumLib.Zrange 0 (r-l+1)) 0-1)*B :=
    ListLib.Znth_map _ _ i 0 0 (by change 0≤i ∧ i<Zlength (SumLib.Zrange 0 (r-l+1));omega)
  rw[hh]
  have hr:Znth i (SumLib.Zrange 0 (r-l+1)) 0=i := by
    unfold SumLib.Zrange
    rw[Int.sub_zero,range_aux_read 0 (r-l+1).toNat i (by omega),Int.zero_add]
  rw[hr]

theorem affine_sum_twice (n:Nat) (lo C B:Int) :
    2*sum ((SumLib.Zrange_aux lo n).map (fun x=>C+x*B))=(n:Int)*(2*C+(2*lo+(n:Int)-1)*B) := by
  induction n generalizing lo with
  | zero => change 2*(0:Int)=0*(2*C+(2*lo+0-1)*B);ring
  | succ n ih =>
    rw[SumLib.Zrange_aux,List.map_cons]
    change 2*((C+lo*B)+sum ((SumLib.Zrange_aux (lo+1) n).map (fun x=>C+x*B)))=(n.succ:Int)*(2*C+(2*lo+(n.succ:Int)-1)*B)
    have hh:=ih (lo+1)
    rw[Int.natCast_succ]
    nlinarith[hh]

def Total (A B l r:Int) : Int := (A+(l-1)*B+A+(r-1)*B)*(r-l+1)/2

theorem segment_sum (A B l r:Int) (hlr:l≤r) : sum (Segment A B l r)=Total A B l r := by
  have hmap:Segment A B l r=(SumLib.Zrange_aux 0 (r-l+1).toNat).map (fun x=>(A+(l-1)*B)+x*B) := by
    unfold Segment SumLib.Zrange
    rw[Int.sub_zero]
    apply List.map_congr_left
    intro i hi
    ring
  rw[hmap]
  have hh:=affine_sum_twice (r-l+1).toNat 0 (A+(l-1)*B) B
  rw[Int.toNat_of_nonneg (by omega : 0≤r-l+1)] at hh
  have he:(r-l+1)*(2*(A+(l-1)*B)+(2*0+(r-l+1)-1)*B)=(A+(l-1)*B+A+(r-1)*B)*(r-l+1) := by ring
  rw[he] at hh
  unfold Total
  omega

theorem segment_bounds (A B l r t:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (hlr:l≤r)
    (htop:A+(r-1)*B≤t) : Bounds (Segment A B l r) t := by
  apply (Forall_Znth (fun x=>0≤x ∧ x≤t) 0 _).mpr
  intro i hi
  rw[segment_length A B l r hlr] at hi
  rw[segment_read A B l r i hi]
  have hlow:0≤(l+i-1)*B := mul_nonneg (by omega) (by omega)
  have hle:(l+i-1)*B≤(r-1)*B := mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

theorem eatable_iff (A B l t m r:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:0≤t) (hm:0≤m) :
    Eatable A B l t m r ↔ l≤r ∧ A+(r-1)*B≤t ∧ Total A B l r≤m*t := by
  constructor
  · intro he
    have hlr:=he.1
    obtain ⟨hs,hcoord⟩:=eatable_resources A B l t m r hm he
    have hh:=hcoord (r-l) (by rw[segment_length A B l r hlr];omega)
    rw[segment_read A B l r (r-l) (by omega),show l+(r-l)-1=r-1 by omega] at hh
    rw[segment_sum A B l r hlr] at hs
    exact ⟨hlr,hh,hs⟩
  · intro ⟨hlr,hheight,hs⟩
    apply resources_eatable A B l t m r hlr hm ht (segment_bounds A B l r t ha hb hl hlr hheight)
    rw[segment_sum A B l r hlr]
    exact hs

theorem total_finset (A B l r:Int) (hlr:l≤r) : Total A B l r=∑i∈Finset.Ico 0 (r-l+1),(A+(l+i-1)*B) := by
  rw[←segment_sum A B l r hlr,←Fishing.range_finset_sum]
  unfold Segment
  rw[SumLib.sum_range_unfold]
  change ((SumLib.Zrange 0 (r-l+1)).map _).foldr (·+·) 0=_
  rw[List.foldr_map]

theorem total_mono (A B l r s:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (hr:l≤r) (hrs:r≤s) :
    Total A B l r≤Total A B l s := by
  rw[total_finset A B l r hr,total_finset A B l s (by omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    rw[Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi hn
    rw[Finset.mem_Ico] at hi
    have hh:0≤(l+i-1)*B:=mul_nonneg (by omega) (by omega)
    omega

theorem eatable_down (A B l t m r s:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:0≤t) (hm:0≤m)
    (hr:l≤r) (hrs:r≤s) (he:Eatable A B l t m s) : Eatable A B l t m r := by
  have hh:=(eatable_iff A B l t m s ha hb hl ht hm).mp he
  apply (eatable_iff A B l t m r ha hb hl ht hm).mpr
  have hmom:(r-1)*B≤(s-1)*B:=mul_le_mul_of_nonneg_right (by omega) (by omega)
  exact ⟨hr,by omega,(total_mono A B l r s ha hb hl hr hrs).trans hh.2.2⟩

theorem query_lower (A B l t m r ans:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:0≤t) (hm:0≤m)
    (hq:QueryAnswer A B ((l,t),m) ans) (he:Eatable A B l t m r) : r≤ans := by
  rcases hq with ⟨hz,hn⟩|⟨ha0,hea,hn⟩
  · exact False.elim (hn (eatable_down A B l t m l r ha hb hl ht hm (le_refl _) he.1 he))
  · by_contra hnle
    exact hn (eatable_down A B l t m (ans+1) r ha hb hl ht hm (by dsimp only at ha0;omega) (by omega) he)

theorem query_upper (A B l t m r ans:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:0≤t) (hm:0≤m)
    (hr:l≤r) (hq:QueryAnswer A B ((l,t),m) ans) (hn:¬Eatable A B l t m r) : ans<r := by
  rcases hq with ⟨hz,hbad⟩|⟨ha0,hea,hbad⟩
  · omega
  · by_contra hnle
    exact hn (eatable_down A B l t m r ans ha hb hl ht hm hr (by omega) hea)

theorem query_minus (A B l t m:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:0≤t) (hm:0≤m)
    (hbad:t<A+(l-1)*B) : QueryAnswer A B ((l,t),m) (-1) := by
  left
  refine ⟨rfl,?_⟩
  intro he
  have hh:=(eatable_iff A B l t m l ha hb hl ht hm).mp he
  omega

theorem height_index (A B i:Int) (ha:1≤A) (hb:1≤B) (hi:1≤i) : i≤A+(i-1)*B := by
  nlinarith[mul_nonneg (show 0≤i-1 by omega) (show 0≤B-1 by omega)]

theorem query_exists (A B l t m:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (ht:1≤t) (hm:1≤m)
    (htu:t≤1000000) (hstart:A+(l-1)*B≤t) :
    ∃ans,l≤ans ∧ ans≤2000000 ∧ QueryAnswer A B ((l,t),m) ans := by
  classical
  let S:Finset Int:=(Finset.Icc l t).filter (fun r=>Eatable A B l t m r)
  have hlmem:l∈S := by
    rw[Finset.mem_filter,Finset.mem_Icc]
    refine ⟨⟨le_refl _,(height_index A B l ha hb hl).trans hstart⟩,?_⟩
    apply (eatable_iff A B l t m l ha hb hl (by omega) (by omega)).mpr
    refine ⟨le_refl _,hstart,?_⟩
    have he:Total A B l l=A+(l-1)*B := by unfold Total;omega
    rw[he]
    nlinarith[mul_nonneg (show 0≤m-1 by omega) (show 0≤t by omega)]
  have hne:S.Nonempty:=⟨l,hlmem⟩
  let ans:=S.max' hne
  have hmem:ans∈S:=Finset.max'_mem S hne
  have hh:=Finset.mem_filter.mp hmem
  have hbnd:=Finset.mem_Icc.mp hh.1
  refine ⟨ans,hbnd.1,by omega,Or.inr ⟨hbnd.1,hh.2,?_⟩⟩
  intro he
  have hfit:=(eatable_iff A B l t m (ans+1) ha hb hl (by omega) (by omega)).mp he
  have hu:ans+1≤t := (height_index A B (ans+1) ha hb (by omega)).trans hfit.2.1
  have hn:ans+1∈S:=Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hu⟩,he⟩
  have hle:=Finset.le_max' S (ans+1) hn
  change ans+1≤ans at hle
  omega

theorem mid_bounds (lo hi:Int) (h:lo<hi) : lo<lo+Z.quot (hi-lo+1) 2 ∧ lo+Z.quot (hi-lo+1) 2≤hi := by
  have he:Z.quot (hi-lo+1) 2=(hi-lo+1)/2:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[he]
  omega

theorem total_quot (A B l r:Int) (ha:1≤A) (hb:1≤B) (hl:1≤l) (hr:l≤r) :
    Z.quot ((A+(l-1)*B+A+(r-1)*B)*(r-l+1)) 2=Total A B l r := by
  apply Int.tdiv_eq_ediv_of_nonneg
  apply mul_nonneg
  · have h1:0≤(l-1)*B:=mul_nonneg (by omega) (by omega)
    have h2:0≤(r-1)*B:=mul_nonneg (by omega) (by omega)
    omega
  · omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P065_535C_tavas_and_karafs_lib
