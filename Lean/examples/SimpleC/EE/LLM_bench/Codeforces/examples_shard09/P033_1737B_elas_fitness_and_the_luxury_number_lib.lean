import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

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

def Luxury (x : Int) : Prop := ∃ q,0<q ∧ (q*q≤x ∧ x<(q+1)*(q+1)) ∧ q∣x
def Pre (_l _r : Int) : Prop := True
noncomputable def Spec (l r out : Int) : Prop := out=SumLib.sum (fun x : Int=>(l≤x ∧ x<r+1) ∧ Luxury x) (fun _=>1)
def ISqrtSpec (v root : Int) : Prop := 0≤root ∧ root*root≤v ∧ v<(root+1)*(root+1)
noncomputable def LuxuryCountUpto (x out : Int) : Prop := out=SumLib.sum (fun z : Int=>(1≤z ∧ z<x+1) ∧ Luxury z) (fun _=>1)
def SqrtSearchBounds (v lo hi : Int) : Prop := lo*lo≤v ∧ v<(hi+1)*(hi+1)
noncomputable def LuxuryBlockPrefix (x s m cnt : Int) : Prop :=
  cnt=3*(s-1)+SumLib.sum (fun k : Int=>(0≤k ∧ k<m) ∧ s*s+k*s≤x) (fun _=>1)

theorem quotient_square_le (v m : Int) (hv : 0≤v) (hm : 0<m) (hq : m≤Z.quot v m) : m*m≤v := by
  have he : Z.quot v m=v/m := Int.tdiv_eq_ediv_of_nonneg hv
  rw [he] at hq
  have hd:=Int.mul_ediv_add_emod v m
  have hr:=Int.emod_nonneg v (by omega : m≠0)
  have hx:=Int.mul_le_mul_of_nonneg_left hq hm.le
  nlinarith
theorem quotient_square_gt (v m : Int) (hv : 0≤v) (hm : 0<m) (hq : Z.quot v m<m) : v<m*m := by
  have he : Z.quot v m=v/m := Int.tdiv_eq_ediv_of_nonneg hv
  rw [he] at hq
  have hd:=Int.mul_ediv_add_emod v m
  have hr:=Int.emod_lt_of_pos v hm
  have hx:=Int.mul_le_mul_of_nonneg_left (show v/m+1≤m by omega) hm.le
  nlinarith
theorem root_range (x s : Int) (hx : 1≤x) (hb : x≤1000000000000000000) (hs : ISqrtSpec x s) :
    1≤s ∧ s≤1000000000 := by
  obtain ⟨h0,hlo,hhi⟩:=hs
  constructor <;> nlinarith
theorem root_unique (z q r : Int) (hq : 0<q) (hqz : q*q≤z ∧ z<(q+1)*(q+1))
    (hr : 0<r) (hrz : r*r≤z ∧ z<(r+1)*(r+1)) : q=r := by
  obtain ⟨hqlo,hqhi⟩:=hqz
  obtain ⟨hrlo,hrhi⟩:=hrz
  nlinarith
theorem block_zero (x s : Int) : LuxuryBlockPrefix x s 0 (3*(s-1)) := by
  unfold LuxuryBlockPrefix
  rw [count_as_sum,SumLib.sum_Z_range_empty 0 0 _ (by omega),Int.add_zero]
theorem block_step (x s m cnt : Int) (hm : 0≤m) (hc : LuxuryBlockPrefix x s m cnt) :
    LuxuryBlockPrefix x s (m+1) (cnt+(if s*s+m*s≤x then 1 else 0)) := by
  unfold LuxuryBlockPrefix at *
  rw [count_as_sum] at hc ⊢
  rw [SumLib.sum_Z_range_extend_right 0 m _ hm]
  rw [hc]
  ring
theorem interval_spec (l r lo hi : Int) (hl : 1≤l) (hr : l≤r)
    (hlo : LuxuryCountUpto (l-1) lo) (hhi : LuxuryCountUpto r hi) : Spec l r (hi-lo) := by
  unfold LuxuryCountUpto at hlo hhi
  unfold Spec
  rw [show l-1+1=l by omega,count_as_sum] at hlo
  rw [count_as_sum] at hhi ⊢
  rw [SumLib.sum_Z_range_split 1 l (r+1) _ (by omega)] at hhi
  omega

noncomputable def luxury_root (z : Int) : Int := if h:Luxury z then Classical.choose h else 0
theorem luxury_root_spec (z : Int) (hz : Luxury z) :
    0<luxury_root z ∧ (luxury_root z*luxury_root z≤z ∧ z<(luxury_root z+1)*(luxury_root z+1)) ∧ luxury_root z∣z := by
  unfold luxury_root
  rw [dif_pos hz]
  exact Classical.choose_spec hz

theorem divmod3 (q k : Int) (hk : 0≤k ∧ k<3) : (3*q+k)/3=q ∧ (3*q+k)%3=k := by
  rw [Int.mul_comm 3 q]
  constructor
  · rw [Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hk.1 hk.2,Int.add_zero]
  · rw [Int.add_comm,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hk.1 hk.2]
def decode (t : Int) : Int := (t/3+1)*(t/3+1)+(t%3)*(t/3+1)
noncomputable def encode (z : Int) : Int := 3*(luxury_root z-1)+(z/luxury_root z-luxury_root z)
theorem block_decode_luxury (q k : Int) (hq : 1≤q) (hk : 0≤k ∧ k<3) : Luxury (q*q+k*q) := by
  refine ⟨q,by omega,⟨?_,?_⟩,q+k,?_⟩ <;> nlinarith
theorem block_root (q k : Int) (hq : 1≤q) (hk : 0≤k ∧ k<3) : luxury_root (q*q+k*q)=q := by
  have hr:=luxury_root_spec _ (block_decode_luxury q k hq hk)
  apply root_unique _ _ q hr.1 hr.2.1 (by omega)
  constructor <;> nlinarith

theorem luxury_coordinates (z : Int) (hz : Luxury z) :
    let q:=luxury_root z
    1≤q ∧ (0≤z/q-q ∧ z/q-q<3) ∧ z=q*q+(z/q-q)*q := by
  have hr:=luxury_root_spec z hz
  have hq:=hr.1
  have hs:=hr.2.1
  have he : z=luxury_root z*(z/luxury_root z) := (Int.mul_ediv_cancel' hr.2.2).symm
  dsimp only
  refine ⟨by omega,⟨?_,?_⟩,?_⟩ <;> nlinarith

theorem decode_encode (z : Int) (hz : Luxury z) : decode (encode z)=z := by
  have hc:=luxury_coordinates z hz
  dsimp only at hc
  have hd:=divmod3 (luxury_root z-1) (z/luxury_root z-luxury_root z) hc.2.1
  unfold decode encode
  rw [hd.1,hd.2]
  have he : luxury_root z-1+1=luxury_root z := by omega
  rw [he]
  exact hc.2.2.symm

theorem encode_decode (t : Int) (ht : 0≤t) : encode (decode t)=t := by
  have hq : 1≤t/3+1 := by have:=Int.ediv_nonneg ht (by omega : (0:Int)≤3);omega
  have hk : 0≤t%3 ∧ t%3<3 := ⟨Int.emod_nonneg t (by omega),Int.emod_lt_of_pos t (by omega)⟩
  have hr:=block_root (t/3+1) (t%3) hq hk
  unfold encode decode
  rw [hr]
  have hd : ((t/3+1)*(t/3+1)+(t%3)*(t/3+1))/(t/3+1)=t/3+1+t%3 := by
    rw [←Int.add_mul,Int.mul_ediv_cancel _ (by omega)]
  rw [hd]
  have he:=Int.mul_ediv_add_emod t 3
  omega

theorem encoded_card (x s : Int) (hx : 1≤x) (hs : ISqrtSpec x s) :
    SumLib.sum (fun z : Int=>(1≤z ∧ z<x+1) ∧ Luxury z) (fun _=>1)=
      SumLib.sum (fun t : Int=>(0≤t ∧ t<3*s) ∧ decode t≤x) (fun _=>1) := by
  obtain ⟨hs0,hslo,hshi⟩:=hs
  apply card_bijection _ _ encode decode
  · intro z hz
    have hr:=luxury_root_spec z hz.2
    have hq:=hr.1
    have hrlo:=hr.2.1.1
    have hc:=luxury_coordinates z hz.2
    dsimp only at hc
    have hqs : luxury_root z≤s := by nlinarith [hz.1.2]
    refine ⟨?_,?_⟩
    · unfold encode;omega
    · rw [decode_encode z hz.2];omega
  · intro t ht
    have hq : 1≤t/3+1 ∧ t/3+1≤s := by omega
    have hk : 0≤t%3 ∧ t%3<3 := ⟨Int.emod_nonneg t (by omega),Int.emod_lt_of_pos t (by omega)⟩
    refine ⟨⟨?_,by omega⟩,block_decode_luxury (t/3+1) (t%3) hq.1 hk⟩
    unfold decode
    nlinarith [hq.1,hk.1]
  · intro z hz;exact decode_encode z hz.2
  · intro t ht;exact encode_decode t ht.1.1

theorem encoded_prefix (x s : Int) (hx : 1≤x) (hs : ISqrtSpec x s) :
    SumLib.sum (fun t : Int=>(0≤t ∧ t<3*s) ∧ decode t≤x) (fun _=>1)=
      3*(s-1)+SumLib.sum (fun k : Int=>(0≤k ∧ k<3) ∧ s*s+k*s≤x) (fun _=>1) := by
  obtain ⟨hs0,hslo,hshi⟩:=hs
  have hs : 1≤s := by nlinarith
  rw [count_as_sum,count_as_sum,SumLib.sum_Z_range_split 0 (3*(s-1)) (3*s) _ (by omega)]
  have hfirst : SumLib.sum (fun t : Int=>0≤t ∧ t<3*(s-1)) (fun t=>@ite Int (decode t≤x) (Classical.propDecidable _) 1 0)=3*(s-1) := by
    have he : SumLib.sum (fun t : Int=>0≤t ∧ t<3*(s-1)) (fun t=>@ite Int (decode t≤x) (Classical.propDecidable _) 1 0)=
        SumLib.sum (fun t : Int=>0≤t ∧ t<3*(s-1)) (fun _=>1) := by
      apply SumLib.sum_Z_range_ext
      intro t ht
      have hq : 1≤t/3+1 ∧ t/3+1≤s-1 := by omega
      have hk : 0≤t%3 ∧ t%3<3 := ⟨Int.emod_nonneg t (by omega),Int.emod_lt_of_pos t (by omega)⟩
      have hd : decode t≤x := by unfold decode;nlinarith [hq.1,hq.2,hk.1,hk.2]
      rw [if_pos hd]
    rw [he,SumLib.sum_Z_range_const 0 (3*(s-1)) 1 (by omega)]
    ring
  rw [hfirst]
  congr 1
  have hshift:=SumLib.sum_Z_range_shift 0 3 (3*(s-1)) (fun t=>@ite Int (decode t≤x) (Classical.propDecidable _) 1 0)
  rw [show (0 : Int)+3*(s-1)=3*(s-1) by omega] at hshift
  rw [show 3+3*(s-1)=3*s by ring] at hshift
  rw [hshift]
  apply SumLib.sum_Z_range_ext
  intro k hk
  have he : k+3*(s-1)=3*(s-1)+k := by ring
  have hd:=divmod3 (s-1) k hk
  have hval : decode (k+3*(s-1))=s*s+k*s := by
    unfold decode
    rw [he,hd.1,hd.2,show s-1+1=s by omega]
  rw [hval]

theorem block_complete (x s cnt : Int) (hx : 1≤x) (hs : ISqrtSpec x s) (hc : LuxuryBlockPrefix x s 3 cnt) :
    LuxuryCountUpto x cnt := by
  unfold LuxuryCountUpto
  rw [encoded_card x s hx hs,encoded_prefix x s hx hs]
  exact hc

theorem count_zero (x : Int) (hx : x≤0) : LuxuryCountUpto x 0 := by
  unfold LuxuryCountUpto
  symm
  apply card_empty
  intro z hz
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P033_1737B_elas_fitness_and_the_luxury_number_lib


