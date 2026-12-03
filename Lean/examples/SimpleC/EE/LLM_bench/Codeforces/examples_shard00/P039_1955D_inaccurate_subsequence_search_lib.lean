import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P:=Classical.propDecidable P
namespace Gambit
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib (digit_count_card)
end Gambit
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (slice_length slice_read slice_snoc append_read append_last)
end Wood
noncomputable def Matches (a b:List Int) : Int := ((Finset.Ico 0 (Zlength b)).filter (fun i=>Znth i a 0=Znth i b 0)).card
noncomputable def GoodWindow (b window:List Int) (k:Int) : Prop :=
  ∃rearranged,window.Perm rearranged ∧ Zlength rearranged=Zlength b ∧ k≤Matches rearranged b
def Pre (k:Int) (a b:List Int) : Prop := (1≤k ∧ k≤Zlength b) ∧ Zlength b≤Zlength a ∧ Zlength a≤200000 ∧
  Forall (fun x=>1≤x ∧ x≤1000000) a ∧ Forall (fun x=>1≤x ∧ x≤1000000) b
noncomputable def Spec (k:Int) (a b:List Int) (out:Int) : Prop :=
  out=(((Finset.Ico 0 (Zlength a-Zlength b+1)).filter (fun l=>GoodWindow b (sublist l (l+Zlength b) a) k)).card:Int)
def z_min (x y:Int):Int:=min x y
def Occurrences (xs:List Int) (value:Int) : Int:=(xs.count value:Int)
def FrequencyTable (xs table:List Int) : Prop := Zlength table=1000001 ∧
  ∀value,0≤value ∧ value<1000001→ Znth value table 0=Occurrences xs value
noncomputable def TableMatchScore (need_table have_table:List Int) (score:Int) : Prop :=
  score=∑value∈Finset.Ico 0 1000001,min (Znth value need_table 0) (Znth value have_table 0)
noncomputable def CountedGoodWindows (k:Int) (values b:List Int) (upto answer:Int) : Prop :=
  answer=(((Finset.Ico 0 upto).filter (fun start=>GoodWindow b (sublist start (start+Zlength b) values) k)).card:Int)
def ClearedByPrefix (original source:List Int) (upto:Int) (table:List Int) : Prop :=
  Zlength table=1000001 ∧
  (∀value,0≤value ∧ value<1000001→ (∀i,0≤i ∧ i<upto→ Znth i source 0≠value)→ Znth value table 0=Znth value original 0) ∧
  ∀i,0≤i ∧ i<upto→ Znth (Znth i source 0) table 0=0

theorem occurrences_card (xs:List Int) (value:Int) : Occurrences xs value=
    (((Finset.Ico 0 (Zlength xs)).filter (fun i=>Znth i xs 0=value)).card:Int) := Gambit.digit_count_card xs value

theorem occurrences_bounds (xs:List Int) (value:Int) : 0≤Occurrences xs value ∧ Occurrences xs value≤Zlength xs := by
  have hh:=List.count_le_length (a:=value) (l:=xs)
  change 0≤(xs.count value:Int) ∧ (xs.count value:Int)≤(xs.length:Int)
  omega

theorem occurrences_append (xs ys:List Int) (value:Int) : Occurrences (xs++ys) value=Occurrences xs value+Occurrences ys value := by
  unfold Occurrences
  rw[List.count_append,Int.natCast_add]

theorem occurrences_cons (xs:List Int) (x value:Int) : Occurrences (x::xs) value=Occurrences xs value+(if x=value then 1 else 0) := by
  unfold Occurrences
  by_cases he:x=value
  · subst x
    rw[List.count_cons_self,Int.natCast_add,Int.natCast_one,if_pos rfl]
  · rw[List.count_cons_of_ne he,if_neg he,Int.add_zero]

theorem occurrences_prefix_step (xs:List Int) (i value:Int) (hi:0≤i ∧ i<Zlength xs) :
    Occurrences (sublist 0 (i+1) xs) value=Occurrences (sublist 0 i xs) value+(if Znth i xs 0=value then 1 else 0) := by
  rw[Wood.slice_snoc xs 0 i hi,occurrences_append,occurrences_cons]
  change _+((0:Int)+_)=_+_
  omega

theorem frequency_empty (xs:List Int) : FrequencyTable (sublist 0 0 xs) (repeat_Z (0:Int) 1000001) := by
  refine ⟨?_,?_⟩
  · change ((List.replicate 1000001 (0:Int)).length:Int)=1000001
    rw[List.length_replicate]
    rfl
  · intro value hv
    change Znth value (List.replicate 1000001 (0:Int)) 0=0
    exact Znth_repeat 0 1000001 value

theorem frequency_prefix_step (xs table:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs)
    (hv:0≤Znth i xs 0 ∧ Znth i xs 0<1000001) (ht:FrequencyTable (sublist 0 i xs) table) :
    FrequencyTable (sublist 0 (i+1) xs) (replace_Znth (Znth i xs 0) (Znth (Znth i xs 0) table 0+1) table) := by
  have hidx:0≤Znth i xs 0 ∧ Znth i xs 0<Zlength table:=by rw[ht.1];exact hv
  refine ⟨by rw[Zlength_replace_Znth];exact ht.1,?_⟩
  intro value hvalue
  rw[occurrences_prefix_step xs i value hi]
  by_cases he:value=Znth i xs 0
  · subst value
    rw[Znth_replace_Znth_Same 0 table _ _ hidx,ht.2 _ hv,if_pos rfl]
  · rw[Znth_replace_Znth_Diff 0 table _ value _ hidx (by rw[ht.1];exact hvalue) (Ne.symm he),ht.2 value hvalue,if_neg (Ne.symm he),Int.add_zero]

theorem table_entry_bounds (xs table:List Int) (value:Int) (ht:FrequencyTable xs table) (hv:0≤value ∧ value<1000001) :
    0≤Znth value table 0 ∧ Znth value table 0≤Zlength xs := by
  rw[ht.2 value hv]
  exact occurrences_bounds xs value

theorem match_zero (xs need_table:List Int) (ht:FrequencyTable xs need_table) :
    TableMatchScore need_table (repeat_Z (0:Int) 1000001) 0 := by
  unfold TableMatchScore
  symm
  apply Finset.sum_eq_zero
  intro value hv
  have hh:=table_entry_bounds xs need_table value ht (Finset.mem_Ico.mp hv)
  have hz:Znth value (repeat_Z (0:Int) 1000001) 0=0:=Znth_repeat 0 1000001 value
  rw[hz,min_eq_right hh.1]

noncomputable def Intersection (xs ys:List Int) : Int :=
  ∑v∈Finset.Ico 0 1000001,min (Occurrences xs v) (Occurrences ys v)

theorem intersection_nil (ys:List Int) : Intersection [] ys=0 := by
  unfold Intersection
  apply Finset.sum_eq_zero
  intro v hv
  have hh:0≤Occurrences ys v:=(occurrences_bounds ys v).1
  exact min_eq_left hh

theorem intersection_perm (xs ys zs:List Int) (hp:ys.Perm zs) : Intersection xs ys=Intersection xs zs := by
  unfold Intersection
  apply Finset.sum_congr rfl
  intro v hv
  have he:Occurrences ys v=Occurrences zs v:=congrArg (fun n:Nat=>(n:Int)) (hp.count_eq v)
  rw[he]

theorem intersection_cons_same (x:Int) (xs ys:List Int) (hx:0≤x ∧ x<1000001) :
    Intersection (x::xs) (x::ys)=1+Intersection xs ys := by
  have he:(∑v∈Finset.Ico 0 1000001,min (Occurrences (x::xs) v) (Occurrences (x::ys) v))=
    ∑v∈Finset.Ico 0 1000001,(min (Occurrences xs v) (Occurrences ys v)+(if v=x then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro v hv
    rw[occurrences_cons,occurrences_cons]
    by_cases he:x=v
    · subst v
      rw[if_pos rfl,min_add_add_right]
    · rw[if_neg he,if_neg (Ne.symm he),Int.add_zero,Int.add_zero,Int.add_zero]
  unfold Intersection
  rw[he,Finset.sum_add_distrib,Finset.sum_ite_eq']
  rw[if_pos (Finset.mem_Ico.mpr hx)]
  omega

theorem intersection_cons_mono (x y:Int) (xs ys:List Int) : Intersection xs ys≤Intersection (x::xs) (y::ys) := by
  unfold Intersection
  apply Finset.sum_le_sum
  intro v hv
  rw[occurrences_cons,occurrences_cons]
  split_ifs <;> omega

theorem permutation_head (x:Int) (ys:List Int) (hx:x∈ys) : ∃rest,ys.Perm (x::rest) := by
  induction ys with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|ht
    · subst y
      exact ⟨ys,List.Perm.refl _⟩
    · obtain ⟨rest,hp⟩:=ih ht
      exact ⟨y::rest,(hp.cons y).trans (List.Perm.swap _ _ _)⟩

theorem intersection_cons_absent (x:Int) (xs ys:List Int) (hx:x∉ys) : Intersection (x::xs) ys=Intersection xs ys := by
  unfold Intersection
  apply Finset.sum_congr rfl
  intro v hv
  rw[occurrences_cons]
  by_cases he:x=v
  · subst v
    have hz:Occurrences ys x=0:=by unfold Occurrences;rw[List.count_eq_zero.mpr hx];rfl
    have hn:0≤Occurrences xs x:=(occurrences_bounds xs x).1
    rw[if_pos rfl,hz,min_eq_right (by omega),min_eq_right hn]
  · rw[if_neg he,Int.add_zero]

theorem matches_range (a b:List Int) : Matches a b=
    SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength b) (fun i=>if Znth i a 0=Znth i b 0 then 1 else 0) := by
  rw[SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.range_finset_sum,Finset.sum_boole]
  rfl

theorem matches_cons (x y:Int) (xs ys:List Int) : Matches (x::xs) (y::ys)=(if x=y then 1 else 0)+Matches xs ys := by
  rw[matches_range,Zlength_cons]
  rw[SumLib.sum_Z_range_cons 0 (Zlength ys+1) _ (by have hh:=Zlength_nonneg ys;omega)]
  have ht:SumLib.sum (fun i:Int=>0+1≤i ∧ i<Zlength ys+1) (fun i=>if Znth i (x::xs) 0=Znth i (y::ys) 0 then 1 else 0)=Matches xs ys := by
    rw[SumLib.sum_Z_range_shift_1 0 (Zlength ys),matches_range]
    apply SumLib.sum_Z_range_ext
    intro i hi
    rw[Znth_cons 0 (i+1) x xs (by omega),Znth_cons 0 (i+1) y ys (by omega),Int.add_sub_cancel]
  rw[ht,Znth0_cons,Znth0_cons]

theorem matches_nonneg (a b:List Int) : 0≤Matches a b := by
  unfold Matches
  omega

theorem matches_le_intersection (a b:List Int) (hlen:Zlength a=Zlength b) (hb:Forall (fun x=>0≤x ∧ x<1000001) b) :
    Matches a b≤Intersection b a := by
  induction b generalizing a with
  | nil =>
    rw[intersection_nil]
    change (((Finset.Ico 0 0).filter _).card:Int)≤0
    rw[Finset.Ico_self,Finset.filter_empty,Finset.card_empty]
    omega
  | cons y ys ih =>
    cases a with
    | nil => rw[Zlength_nil,Zlength_cons] at hlen;have hn:=Zlength_nonneg ys;omega
    | cons x xs =>
      have hy:0≤y ∧ y<1000001:=hb.mem List.mem_cons_self
      have hys:Forall (fun x=>0≤x ∧ x<1000001) ys:=Forall.iff_forall_mem.mpr (fun z hz=>hb.mem (List.mem_cons_of_mem y hz))
      have hlen':Zlength xs=Zlength ys:=by rw[Zlength_cons,Zlength_cons] at hlen;omega
      have htail:=ih xs hlen' hys
      rw[matches_cons]
      by_cases he:x=y
      · subst x
        rw[if_pos rfl,intersection_cons_same y ys xs hy]
        omega
      · rw[if_neg he,Int.zero_add]
        exact htail.trans (intersection_cons_mono y x ys xs)

def Picked : List (Option Int)→List Int
  | []=>[]
  | none::ps=>Picked ps
  | some x::ps=>x::Picked ps

def Alignment (b:List Int) (ps:List (Option Int)) : Prop:=List.Forall₂ (fun x o=>o=none ∨ o=some x) b ps

theorem picked_length (ps:List (Option Int)) : Zlength (Picked ps)≤Zlength ps := by
  induction ps with
  | nil => exact le_refl _
  | cons o ps ih =>
    cases o with
    | none => change Zlength (Picked ps)≤Zlength (none::ps);rw[Zlength_cons];omega
    | some x => change Zlength (x::Picked ps)≤Zlength (some x::ps);rw[Zlength_cons,Zlength_cons];omega

theorem alignment_exists (b w:List Int) (hb:Forall (fun x=>0≤x ∧ x<1000001) b) :
    ∃ps rem,Alignment b ps ∧ w.Perm (Picked ps++rem) ∧ Intersection b w=Zlength (Picked ps) := by
  induction b generalizing w with
  | nil => exact ⟨[],w,List.Forall₂.nil,List.Perm.refl _,intersection_nil w⟩
  | cons x xs ih =>
    have hx:0≤x ∧ x<1000001:=hb.mem List.mem_cons_self
    have hxs:Forall (fun x=>0≤x ∧ x<1000001) xs:=Forall.iff_forall_mem.mpr (fun z hz=>hb.mem (List.mem_cons_of_mem x hz))
    by_cases hin:x∈w
    · obtain ⟨rest,hrest⟩:=permutation_head x w hin
      obtain ⟨ps,rem,hal,hperm,hscore⟩:=ih rest hxs
      refine ⟨some x::ps,rem,List.Forall₂.cons (Or.inr rfl) hal,?_,?_⟩
      · exact hrest.trans (hperm.cons x)
      · rw[intersection_perm (x::xs) w (x::rest) hrest,intersection_cons_same x xs rest hx,hscore]
        change 1+Zlength (Picked ps)=Zlength (x::Picked ps)
        rw[Zlength_cons]
        omega
    · obtain ⟨ps,rem,hal,hperm,hscore⟩:=ih w hxs
      exact ⟨none::ps,rem,List.Forall₂.cons (Or.inl rfl) hal,hperm,(intersection_cons_absent x xs w hin).trans hscore⟩

theorem fill_alignment (b:List Int) (ps:List (Option Int)) (rem:List Int) (hal:Alignment b ps)
    (hlen:Zlength b=Zlength (Picked ps++rem)) :
    ∃r,(Picked ps++rem).Perm r ∧ Zlength r=Zlength b ∧ Zlength (Picked ps)≤Matches r b := by
  induction hal generalizing rem with
  | nil =>
    have he:rem=[]:=by
      change 0=Zlength rem at hlen
      cases rem with
      | nil => rfl
      | cons y ys => rw[Zlength_cons] at hlen;have hn:=Zlength_nonneg ys;omega
    subst rem
    exact ⟨[],List.Perm.refl _,rfl,le_refl _⟩
  | @cons x o xs ps ho hal ih =>
    have hpslen:Zlength ps=Zlength xs := by
      change (ps.length:Int)=(xs.length:Int)
      rw[hal.length_eq]
    rcases ho with rfl|rfl
    · cases rem with
      | nil =>
        change Zlength (x::xs)=Zlength (Picked ps++[]) at hlen
        rw[List.append_nil,Zlength_cons] at hlen
        have hp:=picked_length ps
        omega
      | cons y rem =>
        change Zlength (x::xs)=Zlength (Picked ps++y::rem) at hlen
        have htlen:Zlength xs=Zlength (Picked ps++rem) := by
          rw[Zlength_app,Zlength_cons,Zlength_cons] at hlen
          rw[Zlength_app]
          omega
        obtain ⟨r,hperm,hrlen,hmatch⟩:=ih rem htlen
        refine ⟨y::r,List.perm_middle.trans (hperm.cons y),?_,?_⟩
        · rw[Zlength_cons,Zlength_cons,hrlen]
        · change Zlength (Picked ps)≤Matches (y::r) (x::xs)
          rw[matches_cons]
          split_ifs <;> omega
    · change Zlength (x::xs)=Zlength (x::(Picked ps++rem)) at hlen
      rw[Zlength_cons,Zlength_cons] at hlen
      obtain ⟨r,hperm,hrlen,hmatch⟩:=ih rem (by omega)
      refine ⟨x::r,hperm.cons x,?_,?_⟩
      · rw[Zlength_cons,Zlength_cons,hrlen]
      · change Zlength (x::Picked ps)≤Matches (x::r) (x::xs)
        rw[Zlength_cons,matches_cons,if_pos rfl]
        omega

theorem match_attainable (b w:List Int) (hlen:Zlength b=Zlength w) (hb:Forall (fun x=>0≤x ∧ x<1000001) b) :
    ∃r,w.Perm r ∧ Zlength r=Zlength b ∧ Intersection b w≤Matches r b := by
  obtain ⟨ps,rem,hal,hperm,hscore⟩:=alignment_exists b w hb
  have hl:Zlength b=Zlength (Picked ps++rem) := by
    rw[hlen]
    change (w.length:Int)=((Picked ps++rem).length:Int)
    rw[hperm.length_eq]
  obtain ⟨r,hpr,hrlen,hm⟩:=fill_alignment b ps rem hal hl
  exact ⟨r,hperm.trans hpr,hrlen,by rw[hscore];exact hm⟩

theorem good_window_iff (b w:List Int) (k:Int) (hlen:Zlength w=Zlength b) (hb:Forall (fun x=>0≤x ∧ x<1000001) b) :
    GoodWindow b w k ↔ k≤Intersection b w := by
  constructor
  · intro ⟨r,hperm,hrlen,hmatch⟩
    have hh:=matches_le_intersection r b hrlen hb
    rw[←intersection_perm b w r hperm] at hh
    exact hmatch.trans hh
  · intro hle
    obtain ⟨r,hperm,hrlen,hmatch⟩:=match_attainable b w hlen.symm hb
    exact ⟨r,hperm,hrlen,hle.trans hmatch⟩

theorem occurrences_mass (xs:List Int) (hb:Forall (fun x=>0≤x ∧ x<1000001) xs) :
    (∑v∈Finset.Ico 0 1000001,Occurrences xs v)=Zlength xs := by
  induction xs with
  | nil => apply Finset.sum_eq_zero;intro v hv;rfl
  | cons x xs ih =>
    have hx:0≤x ∧ x<1000001:=hb.mem List.mem_cons_self
    have hxs:Forall (fun x=>0≤x ∧ x<1000001) xs:=Forall.iff_forall_mem.mpr (fun z hz=>hb.mem (List.mem_cons_of_mem x hz))
    have he:(∑v∈Finset.Ico 0 1000001,Occurrences (x::xs) v)=∑v∈Finset.Ico 0 1000001,(Occurrences xs v+if v=x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro v hv
      rw[occurrences_cons]
      by_cases h:x=v
      · subst v;rfl
      · rw[if_neg h,if_neg (Ne.symm h)]
    rw[he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_Ico.mpr hx),ih hxs,Zlength_cons]

theorem table_intersection (xs ys need_table have_table:List Int) (score:Int)
    (hn:FrequencyTable xs need_table) (hh:FrequencyTable ys have_table) (hs:TableMatchScore need_table have_table score) : score=Intersection xs ys := by
  rw[hs]
  apply Finset.sum_congr rfl
  intro v hv
  rw[hn.2 v (Finset.mem_Ico.mp hv),hh.2 v (Finset.mem_Ico.mp hv)]

theorem intersection_bounds (xs ys:List Int) (hb:Forall (fun x=>0≤x ∧ x<1000001) ys) :
    0≤Intersection xs ys ∧ Intersection xs ys≤Zlength ys := by
  refine ⟨?_,?_⟩
  · apply Finset.sum_nonneg
    intro v hv
    exact le_min (occurrences_bounds xs v).1 (occurrences_bounds ys v).1
  · rw[←occurrences_mass ys hb]
    apply Finset.sum_le_sum
    intro v hv
    exact min_le_right _ _

theorem table_score_update (need_table have_table:List Int) (score v new:Int)
    (hlen:Zlength have_table=1000001) (hv:0≤v ∧ v<1000001) (hs:TableMatchScore need_table have_table score) :
    TableMatchScore need_table (replace_Znth v new have_table)
      (score-min (Znth v need_table 0) (Znth v have_table 0)+min (Znth v need_table 0) new) := by
  have hidx:0≤v ∧ v<Zlength have_table:=by omega
  have he:(∑q∈Finset.Ico 0 1000001,min (Znth q need_table 0) (Znth q (replace_Znth v new have_table) 0))=
    ∑q∈Finset.Ico 0 1000001,(min (Znth q need_table 0) (Znth q have_table 0)+
      (if q=v then min (Znth v need_table 0) new-min (Znth v need_table 0) (Znth v have_table 0) else 0)) := by
    apply Finset.sum_congr rfl
    intro q hq
    by_cases he:q=v
    · subst q
      rw[Znth_replace_Znth_Same 0 have_table v new hidx,if_pos rfl]
      omega
    · rw[Znth_replace_Znth_Diff 0 have_table v q new hidx (by have hh:=Finset.mem_Ico.mp hq;omega) (Ne.symm he),if_neg he,Int.add_zero]
  unfold TableMatchScore
  rw[he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_Ico.mpr hv),←hs]
  omega

theorem frequency_push (xs table:List Int) (x:Int) (hx:0≤x ∧ x<1000001) (ht:FrequencyTable xs table) :
    FrequencyTable (xs++[x]) (replace_Znth x (Znth x table 0+1) table) := by
  have hidx:0≤x ∧ x<Zlength table:=by rw[ht.1];exact hx
  refine ⟨by rw[Zlength_replace_Znth];exact ht.1,?_⟩
  intro v hv
  rw[occurrences_append,occurrences_cons]
  change Znth v _ 0=Occurrences xs v+(0+(if x=v then 1 else 0))
  by_cases he:v=x
  · subst v
    rw[Znth_replace_Znth_Same 0 table _ _ hidx,ht.2 x hx,if_pos rfl,Int.zero_add]
  · rw[Znth_replace_Znth_Diff 0 table _ v _ hidx (by rw[ht.1];exact hv) (Ne.symm he),ht.2 v hv,if_neg (Ne.symm he),Int.zero_add,Int.add_zero]

theorem frequency_pop (xs table:List Int) (x:Int) (hx:0≤x ∧ x<1000001) (ht:FrequencyTable (x::xs) table) :
    FrequencyTable xs (replace_Znth x (Znth x table 0-1) table) := by
  have hidx:0≤x ∧ x<Zlength table:=by rw[ht.1];exact hx
  refine ⟨by rw[Zlength_replace_Znth];exact ht.1,?_⟩
  intro v hv
  have hh:=ht.2 v hv
  rw[occurrences_cons] at hh
  by_cases he:v=x
  · subst v
    rw[Znth_replace_Znth_Same 0 table _ _ hidx,hh,if_pos rfl,Int.add_sub_cancel]
  · rw[Znth_replace_Znth_Diff 0 table _ v _ hidx (by rw[ht.1];exact hv) (Ne.symm he),hh,if_neg (Ne.symm he),Int.add_zero]

theorem counted_zero (k:Int) (values b:List Int) : CountedGoodWindows k values b 0 0 := by
  unfold CountedGoodWindows
  rw[Finset.Ico_self,Finset.filter_empty,Finset.card_empty]
  rfl

theorem counted_step (k:Int) (values b:List Int) (upto answer:Int) (hu:0≤upto) (hs:CountedGoodWindows k values b upto answer) :
    CountedGoodWindows k values b (upto+1) (answer+if GoodWindow b (sublist upto (upto+Zlength b) values) k then 1 else 0) := by
  have he:Finset.Ico 0 (upto+1)=insert upto (Finset.Ico 0 upto) := by
    ext i
    simp only[Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold CountedGoodWindows
  rw[he,Finset.filter_insert]
  by_cases hg:GoodWindow b (sublist upto (upto+Zlength b) values) k
  · rw[if_pos hg,if_pos hg,Finset.card_insert_of_notMem (by simp only[Finset.mem_filter,Finset.mem_Ico];omega),Int.natCast_add,Int.natCast_one,←hs]
  · rw[if_neg hg,if_neg hg,Int.add_zero]
    exact hs

theorem counted_bounds (k:Int) (values b:List Int) (upto answer:Int) (hu:0≤upto) (hs:CountedGoodWindows k values b upto answer) : 0≤answer ∧ answer≤upto := by
  have hh:=Finset.card_le_card (Finset.filter_subset (s:=Finset.Ico 0 upto) (fun start=>GoodWindow b (sublist start (start+Zlength b) values) k))
  rw[Int.card_Ico] at hh
  unfold CountedGoodWindows at hs
  omega

theorem counted_spec (k:Int) (values b:List Int) (answer:Int) (hs:CountedGoodWindows k values b (Zlength values-Zlength b+1) answer) : Spec k values b answer := hs

namespace Geo
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib (mem_index nth_mem)
end Geo

theorem slice_length (xs:List Int) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs) : Zlength (sublist lo hi xs)=hi-lo :=
  ListLib.Zlength_sublist lo hi xs hl hh

theorem slice_bounds (xs:List Int) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength xs)
    (hb:∀i,0≤i ∧ i<Zlength xs→ 1≤Znth i xs 0 ∧ Znth i xs 0≤1000000) :
    Forall (fun x=>0≤x ∧ x<1000001) (sublist lo hi xs) := by
  apply (Forall_Znth (fun x=>0≤x ∧ x<1000001) 0 _).mpr
  intro i hi'
  rw[slice_length xs lo hi hl hh] at hi'
  rw[Znth_sublist 0 lo i hi xs hl.1 hi']
  have hv:=hb (i+lo) (by omega)
  omega

theorem window_cons (xs:List Int) (lo hi:Int) (hl:0≤lo ∧ lo<hi) (hh:hi≤Zlength xs) :
    sublist lo hi xs=Znth lo xs 0::sublist (lo+1) hi xs := by
  rw[sublist_split lo hi (lo+1) xs (by omega) (by omega),sublist_single 0 lo xs (by omega)]
  rfl

theorem window_snoc (xs:List Int) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi<Zlength xs) :
    sublist lo (hi+1) xs=sublist lo hi xs++[Znth hi xs 0] := by
  rw[sublist_split lo (hi+1) hi xs hl (by omega),sublist_single 0 hi xs (by omega)]

theorem window_slide (xs table:List Int) (lo hi:Int) (hl:0≤lo ∧ lo<hi) (hh:hi<Zlength xs)
    (hlo:0≤Znth lo xs 0 ∧ Znth lo xs 0<1000001) (hhi:0≤Znth hi xs 0 ∧ Znth hi xs 0<1000001)
    (ht:FrequencyTable (sublist lo hi xs) table) :
    FrequencyTable (sublist (lo+1) (hi+1) xs)
      (replace_Znth (Znth hi xs 0)
        (Znth (Znth hi xs 0) (replace_Znth (Znth lo xs 0) (Znth (Znth lo xs 0) table 0-1) table) 0+1)
        (replace_Znth (Znth lo xs 0) (Znth (Znth lo xs 0) table 0-1) table)) := by
  rw[window_cons xs lo hi hl (by omega)] at ht
  have hpop:=frequency_pop (sublist (lo+1) hi xs) table (Znth lo xs 0) hlo ht
  rw[window_snoc xs (lo+1) hi (by omega) hh]
  exact frequency_push _ _ _ hhi hpop

theorem cleared_initial (original source:List Int) (hl:Zlength original=1000001) : ClearedByPrefix original source 0 original := by
  exact ⟨hl,fun _ _ _=>rfl,fun i hi=>by omega⟩

theorem cleared_step (original source table:List Int) (upto:Int) (hu:0≤upto ∧ upto<Zlength source)
    (hvalues:∀i,0≤i ∧ i<Zlength source→ 0≤Znth i source 0 ∧ Znth i source 0<1000001)
    (hs:ClearedByPrefix original source upto table) :
    ClearedByPrefix original source (upto+1) (replace_Znth (Znth upto source 0) 0 table) := by
  have hv:=hvalues upto hu
  have hidx:0≤Znth upto source 0 ∧ Znth upto source 0<Zlength table:=by rw[hs.1];exact hv
  refine ⟨by rw[Zlength_replace_Znth];exact hs.1,?_,?_⟩
  · intro v hv' hnone
    have hneq:=hnone upto (by omega)
    rw[Znth_replace_Znth_Diff 0 table _ v _ hidx (by rw[hs.1];exact hv') hneq]
    exact hs.2.1 v hv' (fun i hi=>hnone i (by omega))
  · intro i hi
    have hi':0≤i ∧ i<Zlength source:=by omega
    have hx:=hvalues i hi'
    by_cases he:Znth i source 0=Znth upto source 0
    · rw[he,Znth_replace_Znth_Same 0 table _ 0 hidx]
    · rw[Znth_replace_Znth_Diff 0 table _ _ _ hidx (by rw[hs.1];exact hx) (Ne.symm he)]
      have hneq:i≠upto:=by intro hz;subst i;exact he rfl
      exact hs.2.2 i (by omega)

theorem cleared_complete (original xs source table:List Int) (hf:FrequencyTable xs original)
    (hsub:∀x,x∈xs→x∈source) (hs:ClearedByPrefix original source (Zlength source) table) :
    table=repeat_Z (0:Int) 1000001 := by
  have hzlen:Zlength (repeat_Z (0:Int) 1000001)=1000001 := by
    change ((List.replicate 1000001 (0:Int)).length:Int)=1000001
    rw[List.length_replicate]
    rfl
  apply (ListLib.list_eq_ext table _ 0).mpr
  refine ⟨by change Zlength table=Zlength _;rw[hs.1,hzlen],?_⟩
  intro v hv
  change 0≤v ∧ v<Zlength table at hv
  have hv':0≤v ∧ v<1000001:=by rw[hs.1] at hv;exact hv
  have hzero:Znth v (repeat_Z (0:Int) 1000001) 0=0:=Znth_repeat 0 1000001 v
  change Znth v table 0=Znth v (repeat_Z (0:Int) 1000001) 0
  rw[hzero]
  by_cases hin:v∈source
  · obtain ⟨i,hi,he⟩:=Geo.mem_index source v hin
    have hh:=hs.2.2 i hi
    rw[he] at hh
    exact hh
  · have hnone:∀i,0≤i ∧ i<Zlength source→ Znth i source 0≠v := by
      intro i hi he
      apply hin
      rw[←he]
      exact Geo.nth_mem source i hi
    rw[hs.2.1 v hv' hnone,hf.2 v hv']
    unfold Occurrences
    rw[List.count_eq_zero.mpr (fun h=>hin (hsub v h))]
    rfl

theorem slice_mem (xs:List Int) (lo hi x:Int) (hx:x∈sublist lo hi xs) : x∈xs := by
  unfold sublist at hx
  exact List.mem_of_mem_take (List.mem_of_mem_drop hx)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P039_1955D_inaccurate_subsequence_search_lib
