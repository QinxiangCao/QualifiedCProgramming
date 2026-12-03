import SimpleC.SL.LeanPrinterPrelude
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib
import SumLib.ZRange
set_option maxHeartbeats 8000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
open AUXLib MaxMinLib
namespace KP
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib (card_indicator)
end KP
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
noncomputable def Card (lo hi : Int) (P : Int → Prop) : Int := SumLib.sum (fun i:Int=>(lo≤i ∧ i<hi) ∧ P i) (fun _=>1)
def UsesA (kind : Int) : Prop := kind=1 ∨ kind=4 ∨ kind=5 ∨ kind=7
def UsesB (kind : Int) : Prop := kind=2 ∨ kind=4 ∨ kind=6 ∨ kind=7
def UsesC (kind : Int) : Prop := kind=3 ∨ kind=5 ∨ kind=6 ∨ kind=7
noncomputable def Feeds (a b c guests : Int) : Prop := ∃ chosen:Int→Prop,
  Card 1 8 chosen=guests ∧ Card 1 8 (fun k=>chosen k ∧ UsesA k)≤a ∧ Card 1 8 (fun k=>chosen k ∧ UsesB k)≤b ∧ Card 1 8 (fun k=>chosen k ∧ UsesC k)≤c
noncomputable def Spec (a b c out : Int) : Prop := max_value_of_subset (·≤·) (Feeds a b c) id out
def SelectedByMask (mask kind : Int) : Prop := Z.testbit mask (kind-1)=true
def UsesAByBits (kind : Int) : Prop := Z.testbit kind 0=true
def UsesBByBits (kind : Int) : Prop := Z.testbit kind 1=true
def UsesCByBits (kind : Int) : Prop := Z.testbit kind 2=true
noncomputable def FamilyPrefixByBits (mask next cnt need_a need_b need_c : Int) : Prop :=
  cnt=Card 1 next (SelectedByMask mask) ∧ need_a=Card 1 next (fun k=>SelectedByMask mask k ∧ UsesAByBits k) ∧
  need_b=Card 1 next (fun k=>SelectedByMask mask k ∧ UsesBByBits k) ∧ need_c=Card 1 next (fun k=>SelectedByMask mask k ∧ UsesCByBits k)
noncomputable def DishPrefixByBits (mask kind ingredient cnt need_a need_b need_c : Int) : Prop :=
  cnt=Card 1 (kind+1) (SelectedByMask mask) ∧
  need_a=Card 1 (kind+1) (fun k=>SelectedByMask mask k ∧ UsesAByBits k ∧ (k<kind ∨ 0<ingredient)) ∧
  need_b=Card 1 (kind+1) (fun k=>SelectedByMask mask k ∧ UsesBByBits k ∧ (k<kind ∨ 1<ingredient)) ∧
  need_c=Card 1 (kind+1) (fun k=>SelectedByMask mask k ∧ UsesCByBits k ∧ (k<kind ∨ 2<ingredient))
noncomputable def SelectedDishPrefixByBits (mask kind ingredient cnt need_a need_b need_c : Int) : Prop :=
  SelectedByMask mask kind ∧ DishPrefixByBits mask kind ingredient cnt need_a need_b need_c
noncomputable def MaskFeedsByBits (a b c mask guests : Int) : Prop :=
  guests=Card 1 8 (SelectedByMask mask) ∧ Card 1 8 (fun k=>SelectedByMask mask k ∧ UsesAByBits k)≤a ∧
  Card 1 8 (fun k=>SelectedByMask mask k ∧ UsesBByBits k)≤b ∧ Card 1 8 (fun k=>SelectedByMask mask k ∧ UsesCByBits k)≤c
noncomputable def FeedsBeforeMaskByBits (a b c next guests : Int) : Prop := guests=0 ∨ ∃ mask,(0≤mask ∧ mask<next) ∧ MaskFeedsByBits a b c mask guests
noncomputable def BestBeforeMaskByBits (a b c next best : Int) : Prop := max_value_of_subset (·≤·) (FeedsBeforeMaskByBits a b c next) id best

theorem card_sum (lo hi : Int) (P : Int→Prop) : Card lo hi P=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if P i then 1 else 0) := KP.card_indicator lo hi P
theorem card_empty (lo hi : Int) (P : Int→Prop) (h:hi≤lo) : Card lo hi P=0 := by rw[card_sum];exact SumLib.sum_Z_range_empty lo hi _ h
theorem card_ext (lo hi : Int) (P Q : Int→Prop) (h:∀i,lo≤i ∧ i<hi → (P i ↔ Q i)) : Card lo hi P=Card lo hi Q := by
  rw[card_sum,card_sum]
  apply SumLib.sum_ext
  intro i hi
  by_cases hp:P i
  · rw[if_pos hp,if_pos ((h i hi).mp hp)]
  · rw[if_neg hp,if_neg (by intro hq;exact hp ((h i hi).mpr hq))]
theorem card_step (lo hi : Int) (P : Int→Prop) (h:lo≤hi) : Card lo (hi+1) P=Card lo hi P+(if P hi then 1 else 0) := by
  rw[card_sum,card_sum,SumLib.sum_Z_range_extend_right lo hi _ h]
theorem card_bounds (lo hi : Int) (P : Int→Prop) (h:lo≤hi) : 0≤Card lo hi P ∧ Card lo hi P≤hi-lo := by
  rw[card_sum]
  have hh:=SumLib.sum_Z_range_bounds lo hi (fun i=>if P i then 1 else 0) 0 1 h (by intro i hi;dsimp only;split <;> omega)
  simpa only[Int.mul_zero,Int.mul_one] using hh
theorem card_subset (lo hi : Int) (P Q : Int→Prop) (h:∀i,lo≤i ∧ i<hi → P i → Q i) : Card lo hi P≤Card lo hi Q := by
  rw[card_sum,card_sum]
  apply SumLib.sum_Z_range_le
  intro i hi
  by_cases hp:P i
  · rw[if_pos hp,if_pos (h i hi hp)]
  · rw[if_neg hp];split <;> omega
theorem card7 (P : Int→Prop) : Card 1 8 P=(if P 1 then 1 else 0)+(if P 2 then 1 else 0)+(if P 3 then 1 else 0)+(if P 4 then 1 else 0)+(if P 5 then 1 else 0)+(if P 6 then 1 else 0)+(if P 7 then 1 else 0) := by
  rw[card_sum,SumLib.sum_range_unfold]
  change (if P 1 then 1 else 0)+((if P 2 then 1 else 0)+((if P 3 then 1 else 0)+((if P 4 then 1 else 0)+((if P 5 then 1 else 0)+((if P 6 then 1 else 0)+((if P 7 then 1 else 0)+0))))))=_
  omega

def swapKind (k : Int) : Int := if k=3 then 4 else if k=4 then 3 else k
theorem swap_involutive (k : Int) : swapKind (swapKind k)=k := by
  by_cases h3:k=3 <;> by_cases h4:k=4 <;> simp only[swapKind,h3,h4,if_true,if_false] <;> omega
theorem swap_range (k : Int) (hk:1≤k ∧ k<8) : 1≤swapKind k ∧ swapKind k<8 := by
  unfold swapKind
  split
  · omega
  · split <;> omega
theorem card_swap (P : Int→Prop) : Card 1 8 (fun k=>P (swapKind k))=Card 1 8 P := by
  rw[card7,card7]
  simp only[show swapKind 1=1 from rfl,show swapKind 2=2 from rfl,show swapKind 3=4 from rfl,show swapKind 4=3 from rfl,show swapKind 5=5 from rfl,show swapKind 6=6 from rfl,show swapKind 7=7 from rfl]
  omega

def encode (b1 b2 b3 b4 b5 b6 b7 : Bool) : Int :=
  (if b1 then 1 else 0)+(if b2 then 2 else 0)+(if b3 then 4 else 0)+(if b4 then 8 else 0)+(if b5 then 16 else 0)+(if b6 then 32 else 0)+(if b7 then 64 else 0)
set_option maxRecDepth 10000 in
theorem encode_bits : ∀ b1 b2 b3 b4 b5 b6 b7:Bool,
    let m:=encode b1 b2 b3 b4 b5 b6 b7
    (0≤m ∧ m<128) ∧ Z.testbit m 0=b1 ∧ Z.testbit m 1=b2 ∧ Z.testbit m 2=b3 ∧ Z.testbit m 3=b4 ∧ Z.testbit m 4=b5 ∧ Z.testbit m 5=b6 ∧ Z.testbit m 6=b7 := by decide


theorem mask_representation (P : Int→Prop) : ∃ m,(0≤m ∧ m<128) ∧ ∀ k,1≤k ∧ k<8 → (SelectedByMask m k ↔ P k) := by
  let m:=encode (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) (decide (P 5)) (decide (P 6)) (decide (P 7))
  have hb:=encode_bits (decide (P 1)) (decide (P 2)) (decide (P 3)) (decide (P 4)) (decide (P 5)) (decide (P 6)) (decide (P 7))
  change (0≤m ∧ m<128) ∧ Z.testbit m 0=decide (P 1) ∧ Z.testbit m 1=decide (P 2) ∧ Z.testbit m 2=decide (P 3) ∧ Z.testbit m 3=decide (P 4) ∧ Z.testbit m 4=decide (P 5) ∧ Z.testbit m 5=decide (P 6) ∧ Z.testbit m 6=decide (P 7) at hb
  refine ⟨m,hb.1,?_⟩
  intro k hk
  have he:k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals unfold SelectedByMask
  · change Z.testbit m 0=true ↔ P 1;rw[hb.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 1=true ↔ P 2;rw[hb.2.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 2=true ↔ P 3;rw[hb.2.2.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 3=true ↔ P 4;rw[hb.2.2.2.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 4=true ↔ P 5;rw[hb.2.2.2.2.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 5=true ↔ P 6;rw[hb.2.2.2.2.2.2.1];simp only[decide_eq_true_eq]
  · change Z.testbit m 6=true ↔ P 7;rw[hb.2.2.2.2.2.2.2];simp only[decide_eq_true_eq]

theorem uses_swap (k : Int) (hk:1≤k ∧ k<8) :
    (UsesAByBits k ↔ UsesA (swapKind k)) ∧ (UsesBByBits k ↔ UsesB (swapKind k)) ∧ (UsesCByBits k ↔ UsesC (swapKind k)) := by
  have he:k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold UsesAByBits UsesBByBits UsesCByBits UsesA UsesB UsesC swapKind <;> decide

theorem card_swap_ingredient (P U V : Int→Prop) (hu:∀k,1≤k ∧ k<8 → (U k ↔ V (swapKind k))) :
    Card 1 8 (fun k=>P (swapKind k) ∧ U k)=Card 1 8 (fun k=>P k ∧ V k) := by
  calc
    _=Card 1 8 (fun k=>P (swapKind k) ∧ V (swapKind k)) := card_ext 1 8 _ _ (by intro k hk;exact and_congr Iff.rfl (hu k hk))
    _=_ := card_swap (fun k=>P k ∧ V k)

theorem mask_feeds_iff (a b c guests : Int) (ha:0≤a) (hb:0≤b) (hc:0≤c) : Feeds a b c guests ↔ FeedsBeforeMaskByBits a b c 128 guests := by
  constructor
  · rintro ⟨P,hcnt,hA,hB,hC⟩
    obtain ⟨m,hm,hsel⟩:=mask_representation (fun k=>P (swapKind k))
    right
    refine ⟨m,hm,?_,?_,?_,?_⟩
    · rw[card_ext 1 8 _ _ hsel,card_swap,hcnt]
    · rw[card_ext 1 8 _ _ (show ∀k,1≤k ∧ k<8 → ((SelectedByMask m k ∧ UsesAByBits k) ↔ (P (swapKind k) ∧ UsesAByBits k)) from fun k hk=>and_congr (hsel k hk) Iff.rfl),card_swap_ingredient P UsesAByBits UsesA (fun k hk=>(uses_swap k hk).1)]
      exact hA
    · rw[card_ext 1 8 _ _ (show ∀k,1≤k ∧ k<8 → ((SelectedByMask m k ∧ UsesBByBits k) ↔ (P (swapKind k) ∧ UsesBByBits k)) from fun k hk=>and_congr (hsel k hk) Iff.rfl),card_swap_ingredient P UsesBByBits UsesB (fun k hk=>(uses_swap k hk).2.1)]
      exact hB
    · rw[card_ext 1 8 _ _ (show ∀k,1≤k ∧ k<8 → ((SelectedByMask m k ∧ UsesCByBits k) ↔ (P (swapKind k) ∧ UsesCByBits k)) from fun k hk=>and_congr (hsel k hk) Iff.rfl),card_swap_ingredient P UsesCByBits UsesC (fun k hk=>(uses_swap k hk).2.2)]
      exact hC
  · rintro (rfl|⟨m,hm,hcnt,hA,hB,hC⟩)
    · refine ⟨fun _=>False,?_,?_,?_,?_⟩
      all_goals rw[card7]
      all_goals try simp only[false_and,if_false,Int.add_zero]
      all_goals first | assumption | rfl
    · refine ⟨fun k=>SelectedByMask m (swapKind k),?_,?_,?_,?_⟩
      · rw[card_swap];exact hcnt.symm
      · rw[card_swap_ingredient (SelectedByMask m) UsesA UsesAByBits (by intro k hk;have hh:=(uses_swap (swapKind k) (swap_range k hk)).1;rw[swap_involutive] at hh;exact hh.symm)]
        exact hA
      · rw[card_swap_ingredient (SelectedByMask m) UsesB UsesBByBits (by intro k hk;have hh:=(uses_swap (swapKind k) (swap_range k hk)).2.1;rw[swap_involutive] at hh;exact hh.symm)]
        exact hB
      · rw[card_swap_ingredient (SelectedByMask m) UsesC UsesCByBits (by intro k hk;have hh:=(uses_swap (swapKind k) (swap_range k hk)).2.2;rw[swap_involutive] at hh;exact hh.symm)]
        exact hC


theorem card_interval_mono (hi : Int) (P : Int→Prop) (hh:1≤hi ∧ hi≤8) : Card 1 hi P≤Card 1 8 P := by
  rw[card_sum,card_sum,SumLib.sum_Z_range_split 1 hi 8 _ hh]
  have hn:0≤SumLib.sum (fun k:Int=>hi≤k ∧ k<8) (fun k=>if P k then 1 else 0) := by
    have hh:=SumLib.sum_Z_range_lower_bound hi 8 (fun k=>if P k then 1 else 0) 0 hh.2 (by intro k hk;dsimp only;split <;> omega)
    simpa only[Int.mul_zero] using hh
  omega

theorem uses_count : Card 1 8 UsesAByBits=4 ∧ Card 1 8 UsesBByBits=4 ∧ Card 1 8 UsesCByBits=4 := by
  rw[card7,card7,card7]
  simp only[UsesAByBits,UsesBByBits,UsesCByBits,show Z.testbit (1:Int) (0:Int)=true from rfl,show Z.testbit (2:Int) (0:Int)=false from rfl,show Z.testbit (3:Int) (0:Int)=true from rfl,show Z.testbit (4:Int) (0:Int)=false from rfl,show Z.testbit (5:Int) (0:Int)=true from rfl,show Z.testbit (6:Int) (0:Int)=false from rfl,show Z.testbit (7:Int) (0:Int)=true from rfl,show Z.testbit (1:Int) (1:Int)=false from rfl,show Z.testbit (2:Int) (1:Int)=true from rfl,show Z.testbit (3:Int) (1:Int)=true from rfl,show Z.testbit (4:Int) (1:Int)=false from rfl,show Z.testbit (5:Int) (1:Int)=false from rfl,show Z.testbit (6:Int) (1:Int)=true from rfl,show Z.testbit (7:Int) (1:Int)=true from rfl,show Z.testbit (1:Int) (2:Int)=false from rfl,show Z.testbit (2:Int) (2:Int)=false from rfl,show Z.testbit (3:Int) (2:Int)=false from rfl,show Z.testbit (4:Int) (2:Int)=true from rfl,show Z.testbit (5:Int) (2:Int)=true from rfl,show Z.testbit (6:Int) (2:Int)=true from rfl,show Z.testbit (7:Int) (2:Int)=true from rfl,Bool.false_eq_true,eq_self,if_false,if_true]
  norm_num

theorem bounded_component (hi : Int) (P U : Int→Prop) (hh:1≤hi ∧ hi≤8) (hu:Card 1 8 U=4)
    (hsub:∀ k,1≤k ∧ k<hi → P k → U k) : 0≤Card 1 hi P ∧ Card 1 hi P≤4 := by
  refine ⟨(card_bounds 1 hi P hh.1).1,?_⟩
  have h1:=card_subset 1 hi P U hsub
  have h2:=card_interval_mono hi U hh
  omega

theorem family_bounds (mask kind cnt a b c : Int) (hk:1≤kind ∧ kind≤8) (hp:FamilyPrefixByBits mask kind cnt a b c) :
    (0≤cnt ∧ cnt≤7) ∧ (0≤a ∧ a≤4) ∧ (0≤b ∧ b≤4) ∧ (0≤c ∧ c≤4) := by
  rcases hp with ⟨rfl,rfl,rfl,rfl⟩
  have hc:=card_bounds 1 kind (SelectedByMask mask) hk.1
  exact ⟨by omega,bounded_component kind _ UsesAByBits hk uses_count.1 (fun k hk hp=>hp.2),bounded_component kind _ UsesBByBits hk uses_count.2.1 (fun k hk hp=>hp.2),bounded_component kind _ UsesCByBits hk uses_count.2.2 (fun k hk hp=>hp.2)⟩

theorem dish_bounds (mask kind ingredient cnt a b c : Int) (hk:1≤kind ∧ kind≤7) (hp:SelectedDishPrefixByBits mask kind ingredient cnt a b c) :
    (0≤cnt ∧ cnt≤7) ∧ (0≤a ∧ a≤4) ∧ (0≤b ∧ b≤4) ∧ (0≤c ∧ c≤4) := by
  rcases hp.2 with ⟨rfl,rfl,rfl,rfl⟩
  have hc:=card_bounds 1 (kind+1) (SelectedByMask mask) (by omega)
  exact ⟨by omega,bounded_component (kind+1) _ UsesAByBits (by omega) uses_count.1 (fun k hk hp=>hp.2.1),bounded_component (kind+1) _ UsesBByBits (by omega) uses_count.2.1 (fun k hk hp=>hp.2.1),bounded_component (kind+1) _ UsesCByBits (by omega) uses_count.2.2 (fun k hk hp=>hp.2.1)⟩

noncomputable def Component (mask kind ingredient pos : Int) (U : Int→Prop) : Int := Card 1 (kind+1) (fun k=>SelectedByMask mask k ∧ U k ∧ (k<kind ∨ pos<ingredient))
theorem component_formula (mask kind ingredient pos : Int) (U : Int→Prop) (hk:1≤kind) :
    Component mask kind ingredient pos U=Card 1 kind (fun k=>SelectedByMask mask k ∧ U k)+(if SelectedByMask mask kind ∧ U kind ∧ pos<ingredient then 1 else 0) := by
  unfold Component
  rw[card_step 1 kind _ hk]
  have he:=card_ext 1 kind (fun k=>SelectedByMask mask k ∧ U k ∧ (k<kind ∨ pos<ingredient)) (fun k=>SelectedByMask mask k ∧ U k) (by
    intro k hk
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,Or.inl hk.2⟩⟩)
  rw[he]
  simp only[lt_self_iff_false,false_or]

theorem component_step (mask kind ingredient pos : Int) (U : Int→Prop) (hk:1≤kind) (hs:SelectedByMask mask kind) :
    Component mask kind (ingredient+1) pos U=Component mask kind ingredient pos U+(if ingredient=pos ∧ U kind then 1 else 0) := by
  rw[component_formula _ _ _ _ _ hk,component_formula _ _ _ _ _ hk]
  by_cases hu:U kind
  · simp only[hs,hu,true_and,and_true]
    split <;> split <;> split <;> omega
  · simp only[hu,and_false,false_and,if_false,Int.add_zero]

theorem family_initial (mask : Int) : FamilyPrefixByBits mask 1 0 0 0 0 := by
  unfold FamilyPrefixByBits
  rw[card_empty 1 1 _ (by omega),card_empty 1 1 _ (by omega),card_empty 1 1 _ (by omega),card_empty 1 1 _ (by omega)]
  exact ⟨rfl,rfl,rfl,rfl⟩
theorem best_initial (a b c : Int) : BestBeforeMaskByBits a b c 0 0 := by
  refine ⟨0,⟨Or.inl rfl,?_⟩,rfl⟩
  intro guests hg
  rcases hg with rfl | ⟨mask,hm,hp⟩
  · exact le_rfl
  · omega

theorem family_enter (mask kind cnt a b c : Int) (hk:1≤kind) (hs:SelectedByMask mask kind) (hp:FamilyPrefixByBits mask kind cnt a b c) :
    SelectedDishPrefixByBits mask kind 0 (cnt+1) a b c := by
  refine ⟨hs,?_,?_,?_,?_⟩
  · rw[card_step 1 kind _ hk,if_pos hs,←hp.1]
  · change a=Component mask kind 0 0 UsesAByBits
    rw[component_formula _ _ _ _ _ hk,if_neg (by omega),Int.add_zero];exact hp.2.1
  · change b=Component mask kind 0 1 UsesBByBits
    rw[component_formula _ _ _ _ _ hk,if_neg (by omega),Int.add_zero];exact hp.2.2.1
  · change c=Component mask kind 0 2 UsesCByBits
    rw[component_formula _ _ _ _ _ hk,if_neg (by omega),Int.add_zero];exact hp.2.2.2

theorem dish_step (mask kind ingredient cnt a b c : Int) (hk:1≤kind) (hp:SelectedDishPrefixByBits mask kind ingredient cnt a b c) :
    SelectedDishPrefixByBits mask kind (ingredient+1) cnt
      (a+(if ingredient=0 ∧ UsesAByBits kind then 1 else 0))
      (b+(if ingredient=1 ∧ UsesBByBits kind then 1 else 0))
      (c+(if ingredient=2 ∧ UsesCByBits kind then 1 else 0)) := by
  refine ⟨hp.1,hp.2.1,?_,?_,?_⟩
  · change a+_=Component mask kind (ingredient+1) 0 UsesAByBits
    rw[component_step _ _ _ _ _ hk hp.1,Component,←hp.2.2.1]
  · change b+_=Component mask kind (ingredient+1) 1 UsesBByBits
    rw[component_step _ _ _ _ _ hk hp.1,Component,←hp.2.2.2.1]
  · change c+_=Component mask kind (ingredient+1) 2 UsesCByBits
    rw[component_step _ _ _ _ _ hk hp.1,Component,←hp.2.2.2.2]

theorem dish_finish (mask kind cnt a b c : Int) (hp:SelectedDishPrefixByBits mask kind 3 cnt a b c) : FamilyPrefixByBits mask (kind+1) cnt a b c := by
  refine ⟨hp.2.1,?_,?_,?_⟩
  · rw[hp.2.2.1]
    exact card_ext 1 (kind+1) _ _ (by intro k hk;exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,Or.inr (by omega)⟩⟩)
  · rw[hp.2.2.2.1]
    exact card_ext 1 (kind+1) _ _ (by intro k hk;exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,Or.inr (by omega)⟩⟩)
  · rw[hp.2.2.2.2]
    exact card_ext 1 (kind+1) _ _ (by intro k hk;exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,Or.inr (by omega)⟩⟩)

theorem family_skip (mask kind cnt a b c : Int) (hk:1≤kind) (hs:¬SelectedByMask mask kind) (hp:FamilyPrefixByBits mask kind cnt a b c) : FamilyPrefixByBits mask (kind+1) cnt a b c := by
  unfold FamilyPrefixByBits
  rw[card_step 1 kind _ hk,card_step 1 kind _ hk,card_step 1 kind _ hk,card_step 1 kind _ hk]
  simp only[hs,false_and,if_false,Int.add_zero]
  exact hp


theorem family_feasible (a b c mask cnt na nb nc : Int) (hp:FamilyPrefixByBits mask 8 cnt na nb nc) :
    MaskFeedsByBits a b c mask cnt ↔ na≤a ∧ nb≤b ∧ nc≤c := by
  unfold MaskFeedsByBits
  rw[←hp.1,←hp.2.1,←hp.2.2.1,←hp.2.2.2]
  exact ⟨fun h=>h.2,fun h=>⟨rfl,h⟩⟩
theorem mask_unique (a b c mask x y : Int) (hx:MaskFeedsByBits a b c mask x) (hy:MaskFeedsByBits a b c mask y) : x=y := hx.1.trans hy.1.symm
theorem before_step (a b c next guests : Int) (hn:0≤next) :
    FeedsBeforeMaskByBits a b c (next+1) guests ↔ FeedsBeforeMaskByBits a b c next guests ∨ MaskFeedsByBits a b c next guests := by
  constructor
  · rintro (hz|⟨mask,hm,hp⟩)
    · exact Or.inl (Or.inl hz)
    · by_cases he:mask=next
      · exact Or.inr (he ▸ hp)
      · exact Or.inl (Or.inr ⟨mask,⟨hm.1,by omega⟩,hp⟩)
  · rintro ((hz|⟨mask,hm,hp⟩)|hp)
    · exact Or.inl hz
    · exact Or.inr ⟨mask,⟨hm.1,by omega⟩,hp⟩
    · exact Or.inr ⟨next,⟨hn,by omega⟩,hp⟩
theorem best_advance (a b c next best out : Int) (hn:0≤next) (hp:BestBeforeMaskByBits a b c next best)
    (hout:out=best ∨ MaskFeedsByBits a b c next out) (hbest:best≤out)
    (hnew:∀ guests,MaskFeedsByBits a b c next guests → guests≤out) : BestBeforeMaskByBits a b c (next+1) out := by
  obtain ⟨v,⟨hv,hmax⟩,he⟩:=hp
  change v=best at he
  subst v
  refine ⟨out,⟨?_,?_⟩,rfl⟩
  · apply (before_step a b c next out hn).mpr
    rcases hout with rfl|hp
    · exact Or.inl hv
    · exact Or.inr hp
  · intro guests hg
    rcases (before_step a b c next guests hn).mp hg with hold|hnow
    · exact le_trans (hmax guests hold) hbest
    · exact hnew guests hnow

theorem best_take (a b c next best cnt na nb nc : Int) (hn:0≤next)
    (hp:BestBeforeMaskByBits a b c next best) (hf:FamilyPrefixByBits next 8 cnt na nb nc)
    (hb:na≤a ∧ nb≤b ∧ nc≤c) (hc:best≤cnt) : BestBeforeMaskByBits a b c (next+1) cnt := by
  have hfeed:=(family_feasible a b c next cnt na nb nc hf).mpr hb
  apply best_advance a b c next best cnt hn hp (Or.inr hfeed) hc
  intro guests hg
  exact le_of_eq (mask_unique a b c next guests cnt hg hfeed)
theorem best_keep (a b c next best cnt na nb nc : Int) (hn:0≤next)
    (hp:BestBeforeMaskByBits a b c next best) (hf:FamilyPrefixByBits next 8 cnt na nb nc)
    (hb:¬(na≤a ∧ nb≤b ∧ nc≤c) ∨ cnt≤best) : BestBeforeMaskByBits a b c (next+1) best := by
  apply best_advance a b c next best best hn hp (Or.inl rfl) le_rfl
  intro guests hg
  have he:guests=cnt := hg.1.trans hf.1.symm
  subst guests
  rcases hb with hbad|hle
  · exact False.elim (hbad ((family_feasible a b c next cnt na nb nc hf).mp hg))
  · exact hle

theorem best_spec (a b c best : Int) (ha:0≤a) (hb:0≤b) (hc:0≤c) (hp:BestBeforeMaskByBits a b c 128 best) : Spec a b c best := by
  obtain ⟨v,⟨hv,hmax⟩,he⟩:=hp
  refine ⟨v,⟨(mask_feeds_iff a b c v ha hb hc).mpr hv,?_⟩,he⟩
  intro guests hg
  exact hmax guests ((mask_feeds_iff a b c guests ha hb hc).mp hg)

theorem shifted_one (n : Int) (hn:0≤n) : Z.shiftl 1 n=Int.ofNat (2^n.toNat) := by
  cases n with
  | ofNat n => simp only[Z.shiftl,Int.shiftLeft_eq'];simp
  | negSucc n => omega
theorem test_nonneg (x n : Int) (hx:0≤x) (hn:0≤n) : Z.testbit x n=Nat.testBit x.toNat n.toNat := by
  cases x <;> cases n <;> first | rfl | omega
theorem test_zero (n : Int) : Z.testbit 0 n=false := by
  cases n <;> simp only[Z.testbit,Nat.zero_testBit]
theorem test_shifted_one (bit n : Int) (hb:0≤bit) (hn:0≤n) : Z.testbit (Z.shiftl 1 bit) n=decide (n=bit) := by
  rw[shifted_one bit hb,test_nonneg (Int.ofNat (2^bit.toNat)) n (Int.natCast_nonneg _) hn]
  change Nat.testBit (2^bit.toNat) n.toNat=decide (n=bit)
  rw[Nat.testBit_two_pow]
  have he:(bit.toNat=n.toNat)=(n=bit) := propext (by omega)
  simp only[he]
theorem land_bit (mask bit : Int) (hb:0≤bit) : Z.land mask (Z.shiftl 1 bit)≠0 ↔ Z.testbit mask bit=true := by
  constructor
  · intro hn
    cases ht:Z.testbit mask bit with
    | true => rfl
    | false =>
      exfalso
      apply hn
      apply Z.bits_inj'
      intro n hn
      rw[Z.land_spec,test_shifted_one bit n hb hn,test_zero]
      by_cases he:n=bit
      · subst n;simp only[ht,Bool.false_and]
      · have hne:decide (n=bit)=false := by exact decide_eq_false he
        rw[hne];exact Bool.and_false _
  · intro ht he
    have hh:=congrArg (fun z=>Z.testbit z bit) he
    change Z.testbit (Z.land mask (Z.shiftl 1 bit)) bit=Z.testbit 0 bit at hh
    rw[Z.land_spec,test_shifted_one bit bit hb hb,test_zero,ht] at hh
    have heq:decide (bit=bit)=true := by exact decide_eq_true rfl
    rw[heq] at hh
    contradiction


theorem small_power (bit : Int) (hb:0≤bit ∧ bit≤6) :
    Z.pow 2 bit=Z.shiftl 1 bit ∧ 1≤Z.shiftl 1 bit ∧ Z.shiftl 1 bit≤64 := by
  have he:bit=0 ∨ bit=1 ∨ bit=2 ∨ bit=3 ∨ bit=4 ∨ bit=5 ∨ bit=6 := by omega
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
theorem signed_shift (bit : Int) (hb:0≤bit ∧ bit≤6) : SimpleC.SL.IntLib.signed_last_nbits (Z.shiftl 1 bit) 32=Z.shiftl 1 bit := by
  have hh:=small_power bit hb
  apply SimpleC.SL.IntLib.signed_last_nbits_eq _ 32 (by decide)
  change -2147483648≤Z.shiftl 1 bit ∧ Z.shiftl 1 bit<2147483648
  omega
theorem signed_power_bounds (bit : Int) (hb:0≤bit ∧ bit≤6) :
    SimpleC.SL.IntLib.signed_last_nbits (1*Z.pow 2 bit) 32≤SimpleC.SL.IntLib.INT_MAX ∧
    SimpleC.SL.IntLib.INT_MIN≤SimpleC.SL.IntLib.signed_last_nbits (1*Z.pow 2 bit) 32 := by
  have hh:=small_power bit hb
  rw[Int.one_mul,hh.1,signed_shift bit hb]
  change Z.shiftl 1 bit≤2147483647 ∧ -2147483648≤Z.shiftl 1 bit
  omega
theorem machine_bit (mask bit : Int) (hb:0≤bit ∧ bit≤6) :
    Z.land mask (SimpleC.SL.IntLib.signed_last_nbits (Z.shiftl 1 bit) 32)≠0 ↔ Z.testbit mask bit=true := by
  rw[signed_shift bit hb]
  exact land_bit mask bit hb.1

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P007_1313A_fast_food_restaurant_lib
