import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def Pre (_a : List Int) : Prop := True
noncomputable def Spec (a : List Int) (out : Int) : Prop :=
  let n:=Zlength a
  out=SumLib.sum (fun q : Int=>(0≤q ∧ q<n*n) ∧
    let i:=Z.div q n;let j:=Z.modulo q n
    (0<i ∧ i<j) ∧ j<n ∧ (sublist 0 i a).foldr Int.add 0=(sublist i j a).foldr Int.add 0 ∧
      (sublist i j a).foldr Int.add 0=(sublist j n a).foldr Int.add 0) (fun _=>1)
def PrefixSum (a : List Int) (k : Int) : Int := (sublist 0 k a).foldr Int.add 0
noncomputable def FirstCutCount (a : List Int) (third c : Int) : Int :=
  SumLib.sum (fun k : Int=>(1≤k ∧ k<c+1) ∧ PrefixSum a k=third) (fun _=>1)
noncomputable def ValidPairCount (a : List Int) (third c : Int) : Int :=
  SumLib.sum (fun j : Int=>1≤j ∧ j<c+1) (fun j=>if PrefixSum a j=2*third then FirstCutCount a third (j-1) else 0)

theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int)=>1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega

theorem card_bijection {A B : Type} (P : A→Prop) (Q : B→Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (f : A→B) (g : B→A) (hf : ∀ x,P x → Q (f x)) (hg : ∀ y,Q y → P (g y))
    (hgf : ∀ x,P x → g (f x)=x) (hfg : ∀ y,Q y → f (g y)=y) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  let xs:=SumLib.enum (P:=P)
  let ys:=SumLib.enum (P:=Q)
  have hnd : (xs.map f).Nodup := List.Nodup.map_on (fun x hx y hy he=>by
    have hx':= (SumLib.enum_ok x).mpr hx
    have hy':= (SumLib.enum_ok y).mpr hy
    rw [←hgf x hx',←hgf y hy',he]) SumLib.enum_nodup
  have hm : ∀ y,y∈xs.map f ↔ y∈ys := by
    intro y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact (SumLib.enum_ok _).mp (hf x ((SumLib.enum_ok x).mpr hx))
    · intro hy
      have hy':=(SumLib.enum_ok y).mpr hy
      exact List.mem_map.mpr ⟨g y,(SumLib.enum_ok _).mp (hg y hy'),hfg y hy'⟩
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd (fun y hy=>(hm y).mp hy))
  have h2 := List.Subperm.length_le (List.subperm_of_subset (show ys.Nodup from SumLib.enum_nodup) (fun y hy=>(hm y).mpr hy))
  unfold SumLib.sum
  rw [fold_ones,fold_ones]
  change (xs.length:Int)=(ys.length:Int)
  rw [List.length_map] at h1 h2
  omega
theorem card_ext {A : Type} (P Q : A→Prop) [SumLib.Finite P] [SumLib.Finite Q] (he : ∀ x,P x ↔ Q x) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) :=
  card_bijection P Q id id (fun x=>(he x).mp) (fun x=>(he x).mpr) (fun _ _=>rfl) (fun _ _=>rfl)
theorem card_empty {A : Type} (P : A→Prop) [SumLib.Finite P] (he : ∀ x,¬P x) : SumLib.sum P (fun _=>1)=0 := by
  have hn : SumLib.enum (P:=P)=[] := by
    cases h:SumLib.enum (P:=P) with
    | nil => rfl
    | cons x xs =>
      have hx : x∈SumLib.enum (P:=P) := by rw[h];exact List.mem_cons_self
      exact False.elim (he x ((SumLib.enum_ok x).mpr hx))
  unfold SumLib.sum
  rw [hn]
  rfl
theorem fold_filter_ones {A : Type} (xs : List A) (P : A→Prop) :
    (xs.filter (fun x=>decide (P x))).foldr (fun _ (acc : Int)=>1+acc) 0=
      xs.foldr (fun x acc=>(if P x then 1 else 0)+acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]
theorem count_as_sum (lo hi : Int) (P : Int→Prop) :
    SumLib.sum (fun i : Int=>(lo≤i ∧ i<hi) ∧ P i) (fun _=>1)=
      SumLib.sum (fun i : Int=>lo≤i ∧ i<hi) (fun i=>if P i then 1 else 0) := by
  exact fold_filter_ones (SumLib.Zrange lo hi) P

theorem prefix_zero (a : List Int) : PrefixSum a 0=0 := by
  rfl
theorem sum_append (xs ys : List Int) : (xs++ys).foldr Int.add 0=xs.foldr Int.add 0+ys.foldr Int.add 0 := by
  induction xs with
  | nil => simp only [List.nil_append,List.foldr_nil,Int.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append,List.foldr_cons,ih]
    change x+(xs.foldr Int.add 0+ys.foldr Int.add 0)=(x+xs.foldr Int.add 0)+ys.foldr Int.add 0
    omega
theorem prefix_step (a : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength a) :
    PrefixSum a (i+1)=PrefixSum a i+Znth i a 0 := by
  unfold PrefixSum
  have he : sublist 0 (i+1) a=sublist 0 i a++sublist i (i+1) a := sublist_split 0 (i+1) i a (by omega) (by omega)
  rw [he,sum_append,sublist_single 0 i a hi]
  change (sublist 0 i a).foldr Int.add 0+(Znth i a 0+0)=(sublist 0 i a).foldr Int.add 0+Znth i a 0
  omega
theorem sum_prefix_diff (a : List Int) (lo hi : Int) (hl : 0≤lo) (hh : lo≤hi) (hb : hi≤Zlength a) :
    (sublist lo hi a).foldr Int.add 0=PrefixSum a hi-PrefixSum a lo := by
  unfold PrefixSum
  have he : sublist 0 hi a=sublist 0 lo a++sublist lo hi a := sublist_split 0 hi lo a (by omega) (by omega)
  rw [he,sum_append]
  omega
theorem first_zero (a : List Int) (third : Int) : FirstCutCount a third 0=0 := by
  apply card_empty
  intro k hk
  omega
theorem pair_zero (a : List Int) (third : Int) : ValidPairCount a third 0=0 := by
  apply SumLib.sum_Z_range_empty 1 1 _ (by omega)
theorem first_step (a : List Int) (third c : Int) (hc : 0≤c) :
    FirstCutCount a third (c+1)=FirstCutCount a third c+(if PrefixSum a (c+1)=third then 1 else 0) := by
  unfold FirstCutCount
  rw [count_as_sum,count_as_sum,SumLib.sum_Z_range_extend_right 1 (c+1) _ (by omega)]
  by_cases h : PrefixSum a (c+1)=third <;> simp only [h,↓reduceIte]
theorem pair_step (a : List Int) (third c : Int) (hc : 0≤c) :
    ValidPairCount a third (c+1)=ValidPairCount a third c+(if PrefixSum a (c+1)=2*third then FirstCutCount a third c else 0) := by
  unfold ValidPairCount
  rw [SumLib.sum_Z_range_extend_right 1 (c+1) _ (by omega)]
  rw [show c+1-1=c by omega]

noncomputable def PairCount (a : List Int) (third c : Int) : Int :=
  SumLib.sum (fun p : Int×Int=>(1≤p.1 ∧ p.1<c+1) ∧ (1≤p.2 ∧ p.2<c+1) ∧
    p.2<p.1 ∧ PrefixSum a p.2=third ∧ PrefixSum a p.1=2*third) (fun _=>1)

theorem pair_as_nested (a : List Int) (third c : Int) : PairCount a third c=
    SumLib.sum (fun j : Int=>1≤j ∧ j<c+1) (fun j=>SumLib.sum (fun i : Int=>1≤i ∧ i<c+1)
      (fun i=>if i<j ∧ PrefixSum a i=third ∧ PrefixSum a j=2*third then 1 else 0)) := by
  unfold PairCount SumLib.sum
  change ((SumLib.Zrect 1 (c+1) 1 (c+1)).filter _).foldr _ 0=_
  rw [fold_filter_ones]
  let P : Int×Int→Prop := fun p=>p.2<p.1 ∧ PrefixSum a p.2=third ∧ PrefixSum a p.1=2*third
  let f : Int→Int→Int := fun j i=>if i<j ∧ PrefixSum a i=third ∧ PrefixSum a j=2*third then 1 else 0
  have he : (fun (p : Int×Int) (acc : Int)=>(@ite Int (P p) (Classical.propDecidable _) 1 0)+acc)=
      (fun p acc=>f p.1 p.2+acc) := by
    funext p acc
    dsimp only [P,f]
    by_cases h : p.2<p.1 ∧ PrefixSum a p.2=third ∧ PrefixSum a p.1=2*third <;> simp only [h,↓reduceIte]
  rw [he]
  exact SumLib.fold_Zsum_flat_map_rect (SumLib.Zrange 1 (c+1)) (SumLib.Zrange 1 (c+1)) f

theorem pair_count (a : List Int) (third c : Int) (hc : 0≤c) : ValidPairCount a third c=PairCount a third c := by
  rw [pair_as_nested]
  apply SumLib.sum_Z_range_ext
  intro j hj
  by_cases he : PrefixSum a j=2*third
  · rw [if_pos he]
    unfold FirstCutCount
    rw [show j-1+1=j by omega,count_as_sum]
    rw [SumLib.sum_Z_range_split 1 j (c+1) _ (by omega)]
    have ht : SumLib.sum (fun i : Int=>j≤i ∧ i<c+1)
        (fun i=>if i<j ∧ PrefixSum a i=third ∧ PrefixSum a j=2*third then 1 else 0)=0 := by
      apply SumLib.sum_Z_range_eq_zero
      intro i hi
      rw [if_neg (by omega)]
    rw [ht,Int.add_zero]
    apply SumLib.sum_Z_range_ext
    intro i hi
    simp only [hi.2,he,true_and,and_true]
    by_cases h : PrefixSum a i=third <;> simp only [h,↓reduceIte]
  · rw [if_neg he]
    symm
    apply SumLib.sum_Z_range_eq_zero
    intro i hi
    rw [if_neg (fun h=>he h.2.2)]

theorem encode_divmod (i j n : Int) (hn : 0<n) (hj : 0≤j ∧ j<n) :
    Z.div (i*n+j) n=i ∧ Z.modulo (i*n+j) n=j := by
  constructor
  · unfold Z.div
    rw [Int.fdiv_eq_ediv_of_nonneg _ hn.le,Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hj.1 hj.2,Int.add_zero]
  · unfold Z.modulo
    rw [Int.fmod_eq_emod_of_nonneg _ hn.le,Int.add_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hj.1 hj.2]

theorem encoded_count (a : List Int) (third n : Int) (hn : 0<n) :
    ValidPairCount a third (n-1)=SumLib.sum (fun q : Int=>(0≤q ∧ q<n*n) ∧
      0<Z.div q n ∧ Z.div q n<Z.modulo q n ∧ Z.modulo q n<n ∧
      PrefixSum a (Z.div q n)=third ∧ PrefixSum a (Z.modulo q n)=2*third) (fun _=>1) := by
  rw [pair_count a third (n-1) (by omega)]
  unfold PairCount
  rw [show n-1+1=n by omega]
  apply card_bijection _ _ (fun p : Int×Int=>p.2*n+p.1) (fun q=>(Z.modulo q n,Z.div q n))
  · intro p hp
    have hd:=encode_divmod p.2 p.1 n hn (by omega)
    rw [hd.1,hd.2]
    have hl:=Int.mul_nonneg (show 0≤p.2 by omega) hn.le
    have hu:=Int.mul_le_mul_of_nonneg_right (show p.2+1≤n by omega) hn.le
    rw [Int.add_mul,Int.one_mul] at hu
    exact ⟨by omega,by omega,hp.2.2.1,hp.1.2,hp.2.2.2.1,hp.2.2.2.2⟩
  · intro q hq
    exact ⟨by omega,by omega,hq.2.2.1,hq.2.2.2.2.1,hq.2.2.2.2.2⟩
  · intro p hp
    have hd:=encode_divmod p.2 p.1 n hn (by omega)
    exact Prod.ext hd.2 hd.1
  · intro q hq
    change Z.div q n*n+Z.modulo q n=q
    unfold Z.div Z.modulo
    rw [Int.fdiv_eq_ediv_of_nonneg _ hn.le,Int.fmod_eq_emod_of_nonneg _ hn.le,Int.mul_comm]
    exact Int.mul_ediv_add_emod q n

theorem partition_sums (a : List Int) (i j : Int)
    (hi : 0<i ∧ i<j) (hj : j<Zlength a) :
    (sublist 0 i a).foldr Int.add 0=PrefixSum a i ∧
    (sublist i j a).foldr Int.add 0=PrefixSum a j-PrefixSum a i ∧
    (sublist j (Zlength a) a).foldr Int.add 0=PrefixSum a (Zlength a)-PrefixSum a j := by
  exact ⟨rfl,sum_prefix_diff a i j (by omega) (by omega) (by omega),
    sum_prefix_diff a j (Zlength a) (by omega) (by omega) (by omega)⟩

theorem final_spec (a : List Int) (third total : Int) (hn : 0<Zlength a)
    (ht : PrefixSum a (Zlength a)=3*third) (hc : total=ValidPairCount a third (Zlength a-1)) : Spec a total := by
  rw [encoded_count a third (Zlength a) hn] at hc
  unfold Spec
  rw [hc]
  apply card_ext
  intro q
  constructor
  · rintro ⟨hq,hi,hij,hjn,hp1,hp2⟩
    have hs:=partition_sums a (Z.div q (Zlength a)) (Z.modulo q (Zlength a)) ⟨hi,hij⟩ hjn
    exact ⟨hq,⟨hi,hij⟩,hjn,by omega,by omega⟩
  · rintro ⟨hq,hi,hjn,hs1,hs2⟩
    have hs:=partition_sums a (Z.div q (Zlength a)) (Z.modulo q (Zlength a)) hi hjn
    exact ⟨hq,hi.1,hi.2,hjn,by omega,by omega⟩

theorem zero_spec (a : List Int) (total : Int) (ht : total=PrefixSum a (Zlength a))
    (hr : Z.rem total 3≠0) : Spec a 0 := by
  unfold Spec
  dsimp only
  symm
  apply card_empty
  intro q hq
  have hs:=partition_sums a (Z.div q (Zlength a)) (Z.modulo q (Zlength a)) hq.2.1 hq.2.2.1
  have he : total=3*PrefixSum a (Z.div q (Zlength a)) := by
    have h1:=hq.2.2.2.1
    have h2:=hq.2.2.2.2
    omega
  apply hr
  rw [he]
  change (3*PrefixSum a (Z.div q (Zlength a))).tmod 3=0
  exact Int.tmod_eq_zero_of_dvd (dvd_mul_right 3 _)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P068_21C_stripe_2_lib
