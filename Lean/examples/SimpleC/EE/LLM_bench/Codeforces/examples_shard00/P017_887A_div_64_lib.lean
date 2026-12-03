import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import Mathlib.Data.List.Basic
import Init.Data.List.Count
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib
open AUXLib

def Mapping (s indices digits : List Int) : Prop := Forall2 (fun i d=>(0≤i ∧ i<Zlength s) ∧ d=Znth i s 0) indices digits
def ChosenBinaryDigits (s indices digits : List Int) : Prop := 0<Zlength indices ∧ Mapping s indices digits ∧ mono_inc indices
def BinaryValue (digits : List Int) : Int := digits.foldl (fun v c=>2*v+(c-48)) 0
def Pre (s : List Int) : Prop := (1≤Zlength s ∧ Zlength s≤100) ∧ Forall (fun c=>c=48 ∨ c=49) s
def Spec (s : List Int) (out : Int) : Prop := (out=0 ∨ out=1) ∧
  (out=1 ↔ ∃ indices digits,ChosenBinaryDigits s indices digits ∧ BinaryValue digits>0 ∧ (64:Int)∣BinaryValue digits)
def PrefixScan (pref : List Int) (seen_one zeros : Int) : Prop :=
  (seen_one=0 ∧ zeros=0 ∧ 49∉pref) ∨
  (seen_one=1 ∧ ∃ before after,pref=before++49::after ∧ 49∉before ∧ zeros=(after.count 48:Int))

theorem mapping_nonneg (s ids ds : List Int) (h:Mapping s ids ds) : Forall (fun i=>0≤i) ids := by
  induction h with
  | nil => exact Forall.nil
  | cons hh ht ih => exact Forall.cons hh.1.1 ih

theorem mono_map_shift (ids : List Int) (c : Int) (h:mono_inc ids) : mono_inc (ids.map (fun i=>i+c)) := by
  induction ids with
  | nil => exact mono_inc_nil
  | cons i ids ih =>
    rcases (mono_inc_cons i ids).mp h with ⟨hi,ht⟩
    apply (mono_inc_cons (i+c) _).mpr
    refine ⟨?_,ih ht⟩
    apply Forall.iff_forall_mem.mpr;intro j hj
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hj
    have hh:=hi.mem hx;omega

theorem mapping_lift (s ids ds : List Int) (x : Int) (h:Mapping s ids ds) : Mapping (x::s) (ids.map (fun i=>i+1)) ds := by
  induction h with
  | nil => exact Forall2.nil
  | @cons i d ids ds hh ht ih =>
    refine Forall2.cons ⟨?_,?_⟩ ih
    · dsimp only;rw[Zlength_cons];omega
    · rw[Znth_cons 0 (i+1) x s (by omega),show i+1-1=i by omega];exact hh.2

theorem mapping_drop (s ids ds : List Int) (x : Int) (h:Mapping (x::s) ids ds) (hi:Forall (fun i=>0<i) ids) :
    Mapping s (ids.map (fun i=>i+(-1))) ds := by
  induction h with
  | nil => exact Forall2.nil
  | @cons i d ids ds hh ht ih =>
    cases hi with
    | cons hi hit =>
      refine Forall2.cons ⟨?_,?_⟩ (ih hit)
      · dsimp only;have hb:=hh.1;rw[Zlength_cons] at hb;omega
      · have hd:=hh.2;rw[Znth_cons 0 i x s hi] at hd;exact hd

theorem mapping_sublist (s ids ds : List Int) (h:Mapping s ids ds) (hm:mono_inc ids) : ds.Sublist s := by
  induction s generalizing ids ds with
  | nil => cases h with
    | nil => exact List.Sublist.slnil
    | cons hh ht => have hb:=hh.1;rw[Zlength_nil] at hb;omega
  | cons x s ih => cases h with
    | nil => exact List.nil_sublist _
    | @cons i d ids ds hh ht =>
      rcases (mono_inc_cons i ids).mp hm with ⟨hb,hm'⟩
      by_cases he:i=0
      · subst i
        have hd:d=x := hh.2
        subst d
        have hp:Forall (fun j=>0<j) ids := hb
        have hh':=mapping_drop s ids ds x ht hp
        have hs:=ih _ ds hh' (mono_map_shift ids (-1) hm')
        exact hs.cons₂ x
      · have hp:Forall (fun j=>0<j) (i::ids) := by
          refine Forall.cons (by have hi:=hh.1;omega) ?_
          apply Forall.iff_forall_mem.mpr;intro j hj;have hji:=hb.mem hj;have hi:=hh.1;omega
        have hs:=ih _ (d::ds) (mapping_drop s (i::ids) (d::ds) x (Forall2.cons hh ht) hp) (mono_map_shift (i::ids) (-1) hm)
        exact hs.cons x

theorem sublist_mapping (s ds : List Int) (h:ds.Sublist s) : ∃ ids,Mapping s ids ds ∧ mono_inc ids := by
  induction h with
  | slnil => exact ⟨[],Forall2.nil,mono_inc_nil⟩
  | @cons l1 l2 x h ih =>
    rcases ih with ⟨ids,hi,hm⟩
    exact ⟨ids.map (fun i=>i+1),mapping_lift l2 ids l1 x hi,mono_map_shift ids 1 hm⟩
  | @cons₂ l1 l2 x h ih =>
    rcases ih with ⟨ids,hi,hm⟩
    refine ⟨0::ids.map (fun i=>i+1),Forall2.cons ⟨?_,rfl⟩ (mapping_lift l2 ids l1 x hi),?_⟩
    · rw[Zlength_cons];have hn:=Zlength_nonneg l2;omega
    · apply (mono_inc_cons 0 _).mpr
      refine ⟨?_,mono_map_shift ids 1 hm⟩
      have hnn:=mapping_nonneg l2 ids l1 hi
      apply Forall.iff_forall_mem.mpr;intro y hy
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hy
      have hn:=hnn.mem hi;omega

theorem chosen_bits (s ids ds : List Int) (hc:∀ j,0≤j ∧ j<Zlength s → Znth j s 0=48 ∨ Znth j s 0=49) (h:Mapping s ids ds) :
    Forall (fun d=>d=48 ∨ d=49) ds := by
  induction h with
  | nil => exact Forall.nil
  | @cons i d ids ds hh ht ih => exact Forall.cons (hh.2 ▸ hc i hh.1) ih

theorem value_snoc (ds : List Int) (d : Int) : BinaryValue (ds++[d])=2*BinaryValue ds+(d-48) := by
  rw[BinaryValue,List.foldl_append];rfl

theorem last_decompose (ds : List Int) (h:ds≠[]) : ∃ pref last,ds=pref++[last] := by
  induction ds with
  | nil => exact False.elim (h rfl)
  | cons x xs ih => cases xs with
    | nil => exact ⟨[],x,rfl⟩
    | cons y ys =>
      obtain ⟨p,l,hp⟩:=ih (by intro hc;cases hc)
      exact ⟨x::p,l,by rw[hp];rfl⟩
theorem bits_prefix (xs : List Int) (x : Int) (h:Forall (fun d=>d=48 ∨ d=49) (xs++[x])) : Forall (fun d=>d=48 ∨ d=49) xs ∧ (x=48 ∨ x=49) := by
  refine ⟨?_,h.mem (List.mem_append.mpr (Or.inr List.mem_cons_self))⟩
  apply Forall.iff_forall_mem.mpr;intro y hy;exact h.mem (List.mem_append.mpr (Or.inl hy))
theorem peel (ds : List Int) (q : Int) (hq:0<q) (hb:Forall (fun d=>d=48 ∨ d=49) ds) (hv:BinaryValue ds=2*q) :
    ∃ p,ds=p++[48] ∧ BinaryValue p=q ∧ Forall (fun d=>d=48 ∨ d=49) p := by
  have hn:ds≠[] := by intro he;rw[he] at hv;change (0:Int)=2*q at hv;omega
  obtain ⟨p,d,rfl⟩:=last_decompose ds hn
  obtain ⟨hp,hd⟩:=bits_prefix p d hb
  rw[value_snoc] at hv
  rcases hd with rfl|rfl
  · exact ⟨p,rfl,by omega,hp⟩
  · omega

theorem six_suffix (ds : List Int) (hb:Forall (fun d=>d=48 ∨ d=49) ds) (hp:0<BinaryValue ds) (hd:(64:Int)∣BinaryValue ds) :
    ∃ p,ds=p++List.replicate 6 48 ∧ 0<BinaryValue p ∧ Forall (fun d=>d=48 ∨ d=49) p := by
  obtain ⟨q,hq⟩:=hd
  have hpos:0<q := by omega
  obtain ⟨p1,he1,hv1,hb1⟩:=peel ds (32*q) (by omega) hb (by omega)
  obtain ⟨p2,he2,hv2,hb2⟩:=peel p1 (16*q) (by omega) hb1 (by omega)
  obtain ⟨p3,he3,hv3,hb3⟩:=peel p2 (8*q) (by omega) hb2 (by omega)
  obtain ⟨p4,he4,hv4,hb4⟩:=peel p3 (4*q) (by omega) hb3 (by omega)
  obtain ⟨p5,he5,hv5,hb5⟩:=peel p4 (2*q) (by omega) hb4 (by omega)
  obtain ⟨p6,he6,hv6,hb6⟩:=peel p5 (1*q) (by omega) hb5 (by omega)
  refine ⟨p6,?_,by omega,hb6⟩
  rw[he1,he2,he3,he4,he5,he6]
  simp only[List.append_assoc,List.cons_append,List.nil_append]
  rfl

theorem all_zero_value (ds : List Int) (h:Forall (fun d=>d=48) ds) : BinaryValue ds=0 := by
  induction h with
  | nil => rfl
  | @cons d ds hd ht ih => subst d;exact ih
theorem positive_one (ds : List Int) (hb:Forall (fun d=>d=48 ∨ d=49) ds) (hp:0<BinaryValue ds) : (49:Int)∈ds := by
  by_contra hn
  have hz:Forall (fun d=>d=48) ds := by
    apply Forall.iff_forall_mem.mpr;intro d hd
    rcases hb.mem hd with h|h
    · exact h
    · subst d;exact False.elim (hn hd)
  have hv:=all_zero_value ds hz;omega

theorem positive_pattern (ds : List Int) (hb:Forall (fun d=>d=48 ∨ d=49) ds) (hp:0<BinaryValue ds) (hd:(64:Int)∣BinaryValue ds) :
    (49::List.replicate 6 48).Sublist ds := by
  obtain ⟨p,he,hpos,hbits⟩:=six_suffix ds hb hp hd
  have hm:=positive_one p hbits hpos
  rw[he]
  exact (List.singleton_sublist.mpr hm).append (List.Sublist.refl _)

theorem pattern_after_first (before after ds : List Int) (hb:(49:Int)∉before) (h:(49::ds).Sublist (before++49::after)) : ds.Sublist after := by
  induction before with
  | nil => exact List.cons_sublist_cons.mp h
  | cons x xs ih =>
    have hx:x≠49 := by intro he;subst x;exact hb List.mem_cons_self
    have hxs:(49:Int)∉xs := fun hh=>hb (List.mem_cons_of_mem _ hh)
    have hh:(49::ds).Sublist (xs++49::after) := by
      rcases List.cons_sublist_cons'.mp h with h|⟨he,ht⟩
      · exact h
      · exact False.elim (hx he.symm)
    exact ih hxs hh

theorem forces_six (s ids ds : List Int) (seen zeros : Int)
    (hc:∀ j,0≤j ∧ j<Zlength s → Znth j s 0=48 ∨ Znth j s 0=49)
    (h:ChosenBinaryDigits s ids ds) (hp:0<BinaryValue ds) (hd:(64:Int)∣BinaryValue ds) (hs:PrefixScan s seen zeros) : 6≤zeros := by
  have pat: (49::List.replicate 6 48).Sublist s := (positive_pattern ds (chosen_bits s ids ds hc h.2.1) hp hd).trans (mapping_sublist s ids ds h.2.1 h.2.2)
  rcases hs with ⟨_,_,hn⟩|⟨_,before,after,he,hb,hz⟩
  · exact False.elim (hn (List.mem_of_cons_sublist pat))
  · rw[he] at pat
    have htail:=pattern_after_first before after _ hb pat
    have hn:6≤after.count 48 := List.replicate_sublist_iff.mp htail
    omega

theorem choose_six (s : List Int) (seen zeros : Int) (hs:PrefixScan s seen zeros) (hz:6≤zeros) :
    ∃ ids,ChosenBinaryDigits s ids (49::List.replicate 6 48) ∧ BinaryValue (49::List.replicate 6 48)=64 := by
  rcases hs with ⟨_,he,_⟩|⟨_,before,after,he,hb,hcount⟩
  · omega
  · have htail:(List.replicate 6 (48:Int)).Sublist after := List.replicate_sublist_iff.mpr (by omega)
    have hpat:(49::List.replicate 6 (48:Int)).Sublist s := by
      rw[he];exact (htail.cons₂ 49).trans (List.sublist_append_right before _)
    obtain ⟨ids,hm,hi⟩:=sublist_mapping s _ hpat
    have hlen:ids.length=7 := hm.length_eq
    exact ⟨ids,⟨by change 0<(ids.length:Int);omega,hm,hi⟩,by rfl⟩

theorem terminated_read (s : List Int) (i : Int) (hi:0≤i ∧ i≤Zlength s) (hn:Znth i (s++[0]) 0≠0) :
    i<Zlength s ∧ Znth i (s++[0]) 0=Znth i s 0 := by
  have hb:i<Zlength s := by
    by_contra hc
    have he:i=Zlength s := by omega
    rw[he,app_Znth2 0 s [0] _ (le_refl _),Int.sub_self] at hn
    exact hn rfl
  have he:Znth i (s++[0]) 0=Znth i s 0 := ListLib.app_Znth1 0 s [0] i ⟨hi.1,hb⟩
  exact ⟨hb,he⟩
theorem terminated_end (s : List Int) (i : Int) (hi:0≤i ∧ i≤Zlength s)
    (hc:∀ j,0≤j ∧ j<Zlength s → Znth j s 0=48 ∨ Znth j s 0=49) (hz:Znth i (s++[0]) 0=0) : sublist 0 i s=s := by
  have he:i=Zlength s := by
    by_contra hn
    have hb:i<Zlength s := by omega
    have hr:Znth i (s++[0]) 0=Znth i s 0 := ListLib.app_Znth1 0 s [0] i ⟨hi.1,hb⟩
    have hv:=hc i ⟨hi.1,hb⟩;omega
  rw[he,sublist_self s _ rfl]
theorem prefix_snoc (s : List Int) (i : Int) (hi:0≤i ∧ i<Zlength s) : sublist 0 (i+1) s=sublist 0 i s++[Znth i s 0] := by
  rw[sublist_split 0 (i+1) i s (by omega) (by omega),sublist_single 0 i s hi]

theorem scan_empty (s : List Int) : PrefixScan (sublist 0 0 s) 0 0 := by
  exact Or.inl ⟨rfl,rfl,by intro h;exact List.not_mem_nil h⟩
theorem scan_one (s : List Int) (i seen zeros : Int) (hi:0≤i ∧ i<Zlength s) (hc:Znth i s 0=49) (h:PrefixScan (sublist 0 i s) seen zeros) :
    PrefixScan (sublist 0 (i+1) s) 1 zeros := by
  rw[prefix_snoc s i hi,hc]
  right;refine ⟨rfl,?_⟩
  rcases h with ⟨hseen,hzero,hn⟩|⟨hseen,before,after,he,hn,hzero⟩
  · exact ⟨sublist 0 i s,[],rfl,hn,hzero⟩
  · refine ⟨before,after++[49],?_,hn,?_⟩
    · rw[he,List.append_assoc];rfl
    · rw[List.count_append];simpa only[List.count_cons,List.count_nil,show ((49:Int)==48)=false from rfl,↓reduceIte,Nat.add_zero] using hzero

theorem scan_zero_seen (s : List Int) (i zeros : Int) (hi:0≤i ∧ i<Zlength s) (hc:Znth i s 0=48) (h:PrefixScan (sublist 0 i s) 1 zeros) :
    PrefixScan (sublist 0 (i+1) s) 1 (zeros+1) := by
  rw[prefix_snoc s i hi,hc]
  rcases h with ⟨he,_,_⟩|⟨_,before,after,he,hn,hzero⟩
  · omega
  · right;refine ⟨rfl,before,after++[48],?_,hn,?_⟩
    · rw[he,List.append_assoc];rfl
    · rw[List.count_append,List.count_cons,List.count_nil]
      simp only[BEq.rfl,↓reduceIte,Nat.cast_add,Nat.cast_one,Nat.cast_zero,Int.zero_add]
      omega

theorem scan_zero_unseen (s : List Int) (i zeros : Int) (hi:0≤i ∧ i<Zlength s) (hc:Znth i s 0=48) (h:PrefixScan (sublist 0 i s) 0 zeros) :
    PrefixScan (sublist 0 (i+1) s) 0 zeros := by
  rw[prefix_snoc s i hi,hc]
  rcases h with ⟨_,hz,hn⟩|⟨he,_⟩
  · left;refine ⟨rfl,hz,?_⟩
    intro hm;rcases List.mem_append.mp hm with hm|hm
    · exact hn hm
    · have he:(49:Int)=48 := List.mem_singleton.mp hm;omega
  · omega

theorem spec_yes (s : List Int) (seen zeros : Int) (hs:PrefixScan s seen zeros) (hz:6≤zeros) : Spec s 1 := by
  obtain ⟨ids,hc,hv⟩:=choose_six s seen zeros hs hz
  refine ⟨Or.inr rfl,?_,fun _=>rfl⟩
  intro _;refine ⟨ids,49::List.replicate 6 48,hc,by omega,?_⟩
  rw[hv]
theorem spec_no (s : List Int) (seen zeros : Int) (hs:PrefixScan s seen zeros) (hz:zeros<6)
    (hc:∀ j,0≤j ∧ j<Zlength s → Znth j s 0=48 ∨ Znth j s 0=49) : Spec s 0 := by
  refine ⟨Or.inl rfl,?_,?_⟩
  · intro h;omega
  · rintro ⟨ids,ds,hc',hp,hd⟩
    have hh:=forces_six s ids ds seen zeros hc hc' hp hd hs;omega
end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P017_887A_div_64_lib
