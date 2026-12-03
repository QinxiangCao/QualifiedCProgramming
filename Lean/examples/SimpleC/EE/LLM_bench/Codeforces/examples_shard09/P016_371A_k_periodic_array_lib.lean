import SimpleC.SL.LeanPrinterPrelude
import AUXLib.ListLib.Arithmetic
import AUXLib.MonotonicList
import MaxMinLib.Interface
import SumLib.ZRect
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib
open AUXLib MaxMinLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
def KPeriodic (k : Int) (a : List Int) : Prop := k∣Zlength a ∧ ∀ i,0≤i ∧ i<Zlength a-k → Znth i a 0=Znth (i+k) a 0
noncomputable def DifferenceCount (a b : List Int) : Int := SumLib.sum (fun i:Int=>(0≤i ∧ i<Zlength a) ∧ Znth i a 0≠Znth i b 0) (fun _=>1)
def Pre (k : Int) (a : List Int) : Prop := k∣Zlength a
noncomputable def Spec (k : Int) (a : List Int) (out : Int) : Prop := min_value_of_subset (·≤·) (fun d=>∃ b,Zlength b=Zlength a ∧ Forall (fun x=>x=1 ∨ x=2) b ∧ KPeriodic k b ∧ d=DifferenceCount a b) id out
noncomputable def ResidueValueCount (k r upto value : Int) (a : List Int) : Int := SumLib.sum (fun i:Int=>(0≤i ∧ i<Zlength a) ∧ i<upto ∧ Z.modulo i k=r ∧ Znth i a 0=value) (fun _=>1)
noncomputable def ResidueChangeCost (k r : Int) (a : List Int) : Int := min (ResidueValueCount k r (Zlength a) 1 a) (ResidueValueCount k r (Zlength a) 2 a)
noncomputable def ProcessedChangeCost (k r : Int) (a : List Int) : Int := ((List.range r.toNat).map (fun (rn:Nat)=>ResidueChangeCost k (rn:Int) a)).foldr (·+·) 0
noncomputable def PrefixCost (k r : Int) (a : List Int) (changes : Int) : Prop := changes=ProcessedChangeCost k r a
noncomputable def ResidueScan (k r upto : Int) (a : List Int) (ones twos : Int) : Prop := ones=ResidueValueCount k r upto 1 a ∧ twos=ResidueValueCount k r upto 2 a

theorem card_indicator (lo hi : Int) (P : Int → Prop) : SumLib.sum (fun i:Int=>(lo≤i ∧ i<hi) ∧ P i) (fun _=>1)=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if P i then 1 else 0) := by
  change ((SumLib.Zrange lo hi).filter (fun i=>@decide (P i) (SumLib.prop_dec (P i)))).foldr (fun _ acc=>(1:Int)+acc) 0=(SumLib.Zrange lo hi).foldr (fun i acc=>(if P i then 1 else 0)+acc) 0
  generalize SumLib.Zrange lo hi=xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hp:P x
    · rw[List.filter_cons,if_pos (decide_eq_true hp),List.foldr_cons,List.foldr_cons,ih,if_pos hp]
    · rw[List.filter_cons,if_neg (by simp only[decide_eq_true_eq];exact hp),List.foldr_cons,if_neg hp,Int.zero_add,ih]
theorem mod_eq (x k : Int) (hk:0≤k) : Z.modulo x k=x%k := Int.fmod_eq_emod_of_nonneg x hk
theorem residue_sum (k r upto value : Int) (a : List Int) : ResidueValueCount k r upto value a=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>if i<upto ∧ Z.modulo i k=r ∧ Znth i a 0=value then 1 else 0) := by
  unfold ResidueValueCount
  rw[card_indicator]
  apply SumLib.sum_ext
  intro i hi
  by_cases hp:i<upto ∧ Z.modulo i k=r ∧ Znth i a 0=value <;> simp only[hp,ite_true,ite_false]
theorem residue_nonneg (k r upto value : Int) (a : List Int) : 0≤ResidueValueCount k r upto value a := SumLib.sum_nonneg _ _ (by intro i hi;omega)
theorem residue_zero (k r value : Int) (a : List Int) (hk:0<k) (hr:0≤r ∧ r<k) : ResidueValueCount k r r value a=0 := by
  rw[residue_sum]
  apply SumLib.sum_Z_range_eq_zero
  intro i hi
  rw[if_neg]
  rintro ⟨hir,hm,_⟩
  rw[mod_eq i k (by omega),Int.emod_eq_of_lt hi.1 (by omega)] at hm
  omega
theorem residue_full (k r upto value : Int) (a : List Int) (hu:Zlength a≤upto) : ResidueValueCount k r upto value a=ResidueValueCount k r (Zlength a) value a := by
  rw[residue_sum,residue_sum]
  apply SumLib.sum_Z_range_ext
  intro i hi
  have he:i<upto := by omega
  simp only[he,hi.2,true_and]
theorem processed_zero (k : Int) (a : List Int) : ProcessedChangeCost k 0 a=0 := rfl
theorem processed_step (k r : Int) (a : List Int) (hr:0≤r) : ProcessedChangeCost k (r+1) a=ProcessedChangeCost k r a+ResidueChangeCost k r a := by
  unfold ProcessedChangeCost
  rw[show (r+1).toNat=r.toNat+1 by omega,List.range_succ,List.map_append,List.foldr_append]
  have hfold:∀ xs:List Int,xs.foldr (·+·) (ResidueChangeCost k r a)=xs.foldr (·+·) 0+ResidueChangeCost k r a := by
    intro xs
    induction xs with
    | nil => simp only[List.foldr_nil,Int.zero_add]
    | cons x xs ih => simp only[List.foldr_cons,ih];omega
  simp only[List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Int.add_zero,Int.toNat_of_nonneg hr]
  exact hfold _

theorem sum_delta (lo hi x v : Int) (hx:lo≤x ∧ x<hi) : SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if i=x then v else 0)=v := by
  let f:=fun i:Int=>if i=x then v else 0
  have h1:SumLib.sum (fun i:Int=>lo≤i ∧ i<x) f=0 := SumLib.sum_Z_range_eq_zero lo x f (by intro i hi;exact if_neg (by omega))
  have h2:SumLib.sum (fun i:Int=>x+1≤i ∧ i<hi) f=0 := SumLib.sum_Z_range_eq_zero (x+1) hi f (by intro i hi;exact if_neg (by omega))
  change SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f=v
  rw[SumLib.sum_Z_range_split lo x hi f ⟨hx.1,by omega⟩,h1,SumLib.sum_Z_range_cons x hi f hx.2,h2]
  simp only[f,ite_true,Int.zero_add,Int.add_zero]
theorem residue_interval (k r i j : Int) (hk:0<k) (hi:Z.modulo i k=r) (hj:i≤j ∧ j<i+k) (hm:Z.modulo j k=r) : j=i := by
  rw[mod_eq i k (by omega)] at hi
  rw[mod_eq j k (by omega)] at hm
  have he:(j-i)%k=0 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hm.trans hi.symm)
  rw[Int.emod_eq_of_lt (by omega) (by omega)] at he
  omega
theorem residue_step (k r i value : Int) (a : List Int) (hk:0<k) (hi:0≤i ∧ i<Zlength a) (hm:Z.modulo i k=r) : ResidueValueCount k r (i+k) value a=ResidueValueCount k r i value a+if Znth i a 0=value then 1 else 0 := by
  rw[residue_sum,residue_sum]
  have he:SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength a) (fun j=>if j<i+k ∧ Z.modulo j k=r ∧ Znth j a 0=value then 1 else 0)=
      SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength a) (fun j=>(if j<i ∧ Z.modulo j k=r ∧ Znth j a 0=value then 1 else 0)+(if j=i then (if Znth i a 0=value then 1 else 0) else 0)) := by
    apply SumLib.sum_Z_range_ext
    intro j hj
    by_cases hji:j<i
    · have hjk:j<i+k := by omega
      have hne:j≠i := by omega
      simp only[hji,hjk,hne,true_and,ite_false,Int.add_zero]
    · by_cases hje:j=i
      · subst j
        simp only[hm,show ¬i<i by omega,show i<i+k by omega,true_and,false_and,ite_false,ite_true,Int.zero_add]
      · have hh:¬(j<i+k ∧ Z.modulo j k=r ∧ Znth j a 0=value) := by
          intro hh;exact hje (residue_interval k r i j hk hm ⟨by omega,hh.1⟩ hh.2.1)
        simp only[hh,hji,hje,false_and,ite_false,Int.zero_add]
  rw[he,SumLib.sum_Z_range_add,sum_delta 0 (Zlength a) i _ hi]

theorem processed_sum (k r : Int) (a : List Int) (hr:0≤r) : ProcessedChangeCost k r a=SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>ResidueChangeCost k x a) := by
  have h:∀ n:Nat,ProcessedChangeCost k (n:Int) a=SumLib.sum (fun x:Int=>0≤x ∧ x<(n:Int)) (fun x=>ResidueChangeCost k x a) := by
    intro n
    induction n with
    | zero =>
      change ProcessedChangeCost k 0 a=SumLib.sum (fun x:Int=>0≤x ∧ x<0) (fun x=>ResidueChangeCost k x a)
      rw[processed_zero,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
    | succ n ih =>
      rw[Nat.cast_succ,processed_step k (n:Int) a (by omega),SumLib.sum_Z_range_extend_right 0 (n:Int) _ (by omega),ih]
  have he:(r.toNat:Int)=r := Int.toNat_of_nonneg hr
  rw[←he]
  exact h r.toNat
theorem periodic_mod_nat (k : Int) (a : List Int) (hk:0<k) (hp:KPeriodic k a) (i : Nat) (hi:(i:Int)<Zlength a) : Znth (i:Int) a 0=Znth ((i:Int)%k) a 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hik:(i:Int)<k
    · rw[Int.emod_eq_of_lt (by omega) hik]
    · have hi0:0≤(i:Int)-k := by omega
      have hj:(((i:Int)-k).toNat:Int)=(i:Int)-k := Int.toNat_of_nonneg hi0
      have hjlt:((i:Int)-k).toNat<i := by omega
      have hrec:=ih _ hjlt (by omega)
      rw[hj] at hrec
      have hstep:=hp.2 ((i:Int)-k) ⟨hi0,by omega⟩
      rw[show (i:Int)-k+k=(i:Int) by omega] at hstep
      have he:((i:Int)-k)%k=(i:Int)%k := by rw[Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]
      rw[he] at hrec
      exact hstep.symm.trans hrec
theorem periodic_mod (k : Int) (a : List Int) (hk:0<k) (hp:KPeriodic k a) (i : Int) (hi:0≤i ∧ i<Zlength a) : Znth i a 0=Znth (Z.modulo i k) a 0 := by
  have he:(i.toNat:Int)=i := Int.toNat_of_nonneg hi.1
  have hh:=periodic_mod_nat k a hk hp i.toNat (by omega)
  rw[he] at hh
  rw[mod_eq i k (by omega)]
  exact hh
theorem residue_pair_bound (k r i : Int) (a : List Int) : ResidueValueCount k r i 1 a+ResidueValueCount k r i 2 a≤Zlength a := by
  rw[residue_sum,residue_sum,←SumLib.sum_Z_range_add]
  have hb:=SumLib.sum_Z_range_upper_bound 0 (Zlength a) (fun j=> (if j<i ∧ Z.modulo j k=r ∧ Znth j a 0=1 then 1 else 0)+(if j<i ∧ Z.modulo j k=r ∧ Znth j a 0=2 then 1 else 0)) 1 (Zlength_nonneg a) (by
    intro j hj
    dsimp only
    split <;> split <;> rename_i h1 h2 <;> omega)
  simpa only[Int.sub_zero,Int.mul_one] using hb

theorem delta_le_one (lo hi x : Int) : SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if i=x then 1 else 0)≤1 := by
  by_cases hx:lo≤x ∧ x<hi
  · rw[sum_delta lo hi x 1 hx]
  · have he:SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>if i=x then 1 else 0)=0 := by
      apply SumLib.sum_Z_range_eq_zero
      intro i hi
      exact if_neg (by intro he;subst i;exact hx hi)
    rw[he];omega
theorem processed_bound (k r : Int) (a : List Int) (hr:0≤r) : 0≤ProcessedChangeCost k r a ∧ ProcessedChangeCost k r a≤Zlength a := by
  rw[processed_sum k r a hr]
  constructor
  · apply SumLib.sum_nonneg
    intro x hx
    exact le_min (residue_nonneg k x (Zlength a) 1 a) (residue_nonneg k x (Zlength a) 2 a)
  · have hle:SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>ResidueChangeCost k x a)≤
        SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength a) (fun j=>if Z.modulo j k=x then 1 else 0)) := by
      apply SumLib.sum_le
      intro x hx
      apply le_trans (min_le_left _ _)
      rw[residue_sum]
      apply SumLib.sum_le
      intro j hj
      split <;> split <;> rename_i h1 h2 <;> omega
    rw[SumLib.sum_Z_rect_swap] at hle
    have hb:=SumLib.sum_Z_range_upper_bound 0 (Zlength a) (fun j=>SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>if Z.modulo j k=x then 1 else 0)) 1 (Zlength_nonneg a) (by
      intro j hj
      have he:SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>if Z.modulo j k=x then 1 else 0)=SumLib.sum (fun x:Int=>0≤x ∧ x<r) (fun x=>if x=Z.modulo j k then 1 else 0) := by
        apply SumLib.sum_ext;intro x hx;simp only[eq_comm]
      dsimp only
      rw[he];exact delta_le_one 0 r (Z.modulo j k))
    simp only[Int.sub_zero,Int.mul_one] at hb
    exact le_trans hle hb
noncomputable def Card (n : Int) (P : Int → Prop) : Int := SumLib.sum (fun i:Int=>(0≤i ∧ i<n) ∧ P i) (fun _=>1)
theorem card_sum (n : Int) (P : Int → Prop) : Card n P=SumLib.sum (fun i:Int=>0≤i ∧ i<n) (fun i=>if P i then 1 else 0) := card_indicator 0 n P
theorem card_ext (n : Int) (P Q : Int → Prop) (h:∀ i,0≤i ∧ i<n → (P i ↔ Q i)) : Card n P=Card n Q := by
  rw[card_sum,card_sum]
  apply SumLib.sum_ext
  intro i hi
  rw[propext (h i hi)]
theorem card_partition (n k : Int) (P : Int → Prop) (hk:0<k) :
    SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>Card n (fun i=>Z.modulo i k=r ∧ P i))=Card n P := by
  rw[card_sum]
  have he:SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>Card n (fun i=>Z.modulo i k=r ∧ P i))=
      SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>SumLib.sum (fun i:Int=>0≤i ∧ i<n) (fun i=>if Z.modulo i k=r ∧ P i then 1 else 0)) := by
    apply SumLib.sum_ext;intro r hr;rw[card_sum]
    apply SumLib.sum_ext;intro i hi
    by_cases hp:Z.modulo i k=r ∧ P i <;> simp only[hp,ite_true,ite_false]
  rw[he,SumLib.sum_Z_rect_swap]
  apply SumLib.sum_ext
  intro i hi
  have hm:0≤Z.modulo i k ∧ Z.modulo i k<k := by
    rw[mod_eq i k (by omega)]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hk⟩
  by_cases hp:P i
  · simp only[hp,and_true,ite_true]
    have hd:=sum_delta 0 k (Z.modulo i k) 1 hm
    have he':SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>if Z.modulo i k=r then 1 else 0)=SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>if r=Z.modulo i k then 1 else 0) := by
      apply SumLib.sum_ext;intro r hr;simp only[eq_comm]
    exact he'.trans hd
  · simp only[hp,and_false,ite_false]
    exact SumLib.sum_zero _
noncomputable def Choice (k r : Int) (a : List Int) : Int := if ResidueValueCount k r (Zlength a) 1 a≤ResidueValueCount k r (Zlength a) 2 a then 2 else 1
noncomputable def Candidate (k : Int) (a : List Int) : List Int := List.ofFn (fun i:Fin a.length=>Choice k (Z.modulo (i.val:Int) k) a)
theorem choice_binary (k r : Int) (a : List Int) : Choice k r a=1 ∨ Choice k r a=2 := by unfold Choice;split <;> simp only[eq_self,or_true,true_or]
theorem candidate_length (k : Int) (a : List Int) : Zlength (Candidate k a)=Zlength a := by unfold Zlength Candidate;rw[List.length_ofFn]
theorem candidate_nth (k i : Int) (a : List Int) (hi:0≤i ∧ i<Zlength a) : Znth i (Candidate k a) 0=Choice k (Z.modulo i k) a := by
  have hn:i.toNat<a.length := by change 0≤i ∧ i<(a.length:Int) at hi;omega
  unfold Candidate Znth
  simp only[List.getD_eq_getElem?_getD,List.getElem?_ofFn,hn,↓reduceDIte,Option.getD_some]
  rw[Int.toNat_of_nonneg hi.1]

theorem candidate_binary (k : Int) (a : List Int) : Forall (fun x=>x=1 ∨ x=2) (Candidate k a) := by
  apply (Forall_Znth _ 0 _).mpr
  intro i hi
  rw[candidate_length] at hi
  rw[candidate_nth k i a hi]
  exact choice_binary _ _ _
theorem candidate_periodic (k : Int) (a : List Int) (hk:0<k) (hp:Pre k a) : KPeriodic k (Candidate k a) := by
  refine ⟨by rw[candidate_length];exact hp,?_⟩
  intro i hi
  rw[candidate_length] at hi
  rw[candidate_nth k i a ⟨hi.1,by omega⟩,candidate_nth k (i+k) a ⟨by omega,by omega⟩]
  rw[mod_eq i k (by omega),mod_eq (i+k) k (by omega),Int.add_emod,Int.emod_self,Int.add_zero,Int.emod_emod]
theorem residue_card (k r v : Int) (a : List Int) : ResidueValueCount k r (Zlength a) v a=Card (Zlength a) (fun i=>Z.modulo i k=r ∧ Znth i a 0=v) := by
  rw[residue_sum,card_sum]
  apply SumLib.sum_ext
  intro i hi
  simp only[hi.2,true_and]
  by_cases hh:Z.modulo i k=r ∧ Znth i a 0=v <;> simp only[hh,ite_true,ite_false]
theorem mismatch_constant (k r v : Int) (a b : List Int) (ha:Forall (fun x=>x=1 ∨ x=2) a)
    (hv:v=1 ∨ v=2) (hb:∀ i,0≤i ∧ i<Zlength a → Z.modulo i k=r → Znth i b 0=v) :
    Card (Zlength a) (fun i=>Z.modulo i k=r ∧ Znth i a 0≠Znth i b 0)=
      if v=1 then ResidueValueCount k r (Zlength a) 2 a else ResidueValueCount k r (Zlength a) 1 a := by
  rcases hv with hv|hv <;> subst v
  · rw[if_pos rfl,residue_card]
    apply card_ext
    intro i hi
    have hh:Znth i a 0=1 ∨ Znth i a 0=2 := (Forall_Znth _ 0 a).mp ha i hi
    constructor
    · rintro ⟨hm,hn⟩;rw[hb i hi hm] at hn;exact ⟨hm,by omega⟩
    · rintro ⟨hm,hn⟩;exact ⟨hm,by rw[hb i hi hm];omega⟩
  · rw[if_neg (by omega),residue_card]
    apply card_ext
    intro i hi
    have hh:Znth i a 0=1 ∨ Znth i a 0=2 := (Forall_Znth _ 0 a).mp ha i hi
    constructor
    · rintro ⟨hm,hn⟩;rw[hb i hi hm] at hn;exact ⟨hm,by omega⟩
    · rintro ⟨hm,hn⟩;exact ⟨hm,by rw[hb i hi hm];omega⟩
theorem candidate_residue_cost (k r : Int) (a : List Int) (ha:Forall (fun x=>x=1 ∨ x=2) a) :
    Card (Zlength a) (fun i=>Z.modulo i k=r ∧ Znth i a 0≠Znth i (Candidate k a) 0)=ResidueChangeCost k r a := by
  rw[mismatch_constant k r (Choice k r a) a (Candidate k a) ha (choice_binary k r a) (by
    intro i hi hm;rw[candidate_nth k i a hi,hm])]
  unfold Choice ResidueChangeCost
  split
  · rename_i hh;rw[if_neg (by omega),min_eq_left hh]
  · rename_i hh;rw[if_pos rfl,min_eq_right (by omega)]
theorem difference_partition (k : Int) (a b : List Int) (hk:0<k) : DifferenceCount a b=
    SumLib.sum (fun r:Int=>0≤r ∧ r<k) (fun r=>Card (Zlength a) (fun i=>Z.modulo i k=r ∧ Znth i a 0≠Znth i b 0)) :=
  (card_partition (Zlength a) k (fun i=>Znth i a 0≠Znth i b 0) hk).symm
theorem candidate_cost (k : Int) (a : List Int) (hk:0<k) (ha:Forall (fun x=>x=1 ∨ x=2) a) : DifferenceCount a (Candidate k a)=ProcessedChangeCost k k a := by
  rw[difference_partition k a _ hk,processed_sum k k a (by omega)]
  apply SumLib.sum_ext
  intro r hr
  exact candidate_residue_cost k r a ha
theorem competitor_bound (k : Int) (a b : List Int) (hk:0<k ∧ k≤Zlength a) (hl:Zlength b=Zlength a)
    (ha:Forall (fun x=>x=1 ∨ x=2) a) (hb:Forall (fun x=>x=1 ∨ x=2) b) (hp:KPeriodic k b) :
    ProcessedChangeCost k k a≤DifferenceCount a b := by
  rw[processed_sum k k a (by omega),difference_partition k a b hk.1]
  apply SumLib.sum_le
  intro r hr
  have hv:Znth r b 0=1 ∨ Znth r b 0=2 := (Forall_Znth _ 0 b).mp hb r ⟨hr.1,by omega⟩
  rw[mismatch_constant k r (Znth r b 0) a b ha hv (by
    intro i hi hm
    rw[periodic_mod k b hk.1 hp i ⟨hi.1,by omega⟩,hm])]
  unfold ResidueChangeCost
  split
  · exact min_le_right _ _
  · exact min_le_left _ _
theorem processed_spec (k : Int) (a : List Int) (hk:0<k ∧ k≤Zlength a) (ha:Forall (fun x=>x=1 ∨ x=2) a) (hp:Pre k a) : Spec k a (ProcessedChangeCost k k a) := by
  refine ⟨ProcessedChangeCost k k a,⟨?_,?_⟩,rfl⟩
  · exact ⟨Candidate k a,candidate_length k a,candidate_binary k a,candidate_periodic k a hk.1 hp,(candidate_cost k a hk.1 ha).symm⟩
  · rintro d ⟨b,hl,hb,hperiod,hd⟩
    change ProcessedChangeCost k k a≤d
    rw[hd]
    exact competitor_bound k a b hk hl ha hb hperiod

theorem scan_initial (k r : Int) (a : List Int) (hk:0<k) (hr:0≤r ∧ r<k) : ResidueScan k r r a 0 0 := by
  constructor <;> rw[residue_zero k r _ a hk hr]
theorem progression_mod (k r q : Int) (hk:0<k) (hr:0≤r ∧ r<k) : Z.modulo (r+q*k) k=r := by
  rw[mod_eq _ k (by omega),Int.add_emod,Int.mul_emod,Int.emod_self,Int.mul_zero,Int.zero_emod,Int.add_zero,Int.emod_emod,Int.emod_eq_of_lt hr.1 hr.2]
theorem scan_step_one (k r i ones twos : Int) (a : List Int) (hk:0<k) (hi:0≤i ∧ i<Zlength a)
    (hm:Z.modulo i k=r) (hs:ResidueScan k r i a ones twos) (hv:Znth i a 0=1) : ResidueScan k r (i+k) a (ones+1) twos := by
  constructor
  · rw[residue_step k r i 1 a hk hi hm,if_pos hv,←hs.1]
  · rw[residue_step k r i 2 a hk hi hm,if_neg (by omega),Int.add_zero,←hs.2]
theorem scan_step_two (k r i ones twos : Int) (a : List Int) (hk:0<k) (hi:0≤i ∧ i<Zlength a)
    (hm:Z.modulo i k=r) (hs:ResidueScan k r i a ones twos) (hv:Znth i a 0=2) : ResidueScan k r (i+k) a ones (twos+1) := by
  constructor
  · rw[residue_step k r i 1 a hk hi hm,if_neg (by omega),Int.add_zero,←hs.1]
  · rw[residue_step k r i 2 a hk hi hm,if_pos hv,←hs.2]
theorem scan_bound (k r i ones twos : Int) (a : List Int) (hs:ResidueScan k r i a ones twos) : ones+twos≤Zlength a := by
  rw[hs.1,hs.2];exact residue_pair_bound k r i a
theorem progression_upper (k r q : Int) (a : List Int) (hk:0<k) (hr:0≤r) (hi:r+q*k<Zlength a) (hp:Pre k a) : r+q*k+k≤Zlength a+r := by
  obtain ⟨m,hm⟩:=hp
  have hqm:q<m := by nlinarith
  nlinarith
theorem prefix_step (k r i changes ones twos : Int) (a : List Int) (hr:0≤r) (hi:Zlength a≤i)
    (hp:PrefixCost k r a changes) (hs:ResidueScan k r i a ones twos) : PrefixCost k (r+1) a (changes+min ones twos) := by
  unfold PrefixCost at hp ⊢
  rw[processed_step k r a hr,hp]
  congr 1
  unfold ResidueChangeCost
  rw[hs.1,hs.2,residue_full k r i 1 a hi,residue_full k r i 2 a hi]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P016_371A_k_periodic_array_lib
