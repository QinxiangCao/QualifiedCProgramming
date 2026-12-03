import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import AUXLib.MonotonicList
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Nodup
import Init.Data.Int.Bitwise.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Field.ZMod
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib
open AUXLib SumLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

def IsPositiveGcd (d : Int) (xs : List Int) : Prop :=
  0 < d ∧ xs ≠ [] ∧ d = xs.foldr Z.gcd 0
noncomputable def ExpandedMultiset (vals freq s : List Int) : Prop :=
  Zlength s=freq.sum ∧ List.Forall (fun x => x ∈ vals) s ∧
  ∀ i, 0 ≤ i ∧ i < Zlength vals →
    SumLib.sum (fun j : Int => (0 ≤ j ∧ j < Zlength s) ∧ Znth j s 0=Znth i vals 0) (fun _ => 1)=Znth i freq 0
def select (A s : List Int) : List Int := ((A.zip s).filter (fun q => decide (q.1=1))).map Prod.snd
def ValidSubsetPair (s : List Int) (ab : List Int × List Int) (term : Int) : Prop :=
  let (A,B):=ab
  Zlength A=Zlength s ∧ Zlength B=Zlength s ∧
  List.Forall (fun x => x=0 ∨ x=1) A ∧ List.Forall (fun x => x=0 ∨ x=1) B ∧
  (∀ i,0 ≤ i ∧ i < Zlength s → Znth i B 0 ≤ Znth i A 0) ∧
  B.sum=A.sum-1 ∧ (∃ g, IsPositiveGcd g (select A s) ∧ g=1) ∧
  term=(select A s).sum*(select B s).sum
def AllSubsetPairs (s : List Int) (ps : List (List Int × List Int)) : Prop :=
  ps.Nodup ∧ ∀ q, q ∈ ps ↔ ∃ term, ValidSubsetPair s q term
def maximum_value (vals : List Int) : Int := vals.foldr max 1
def aggregate_arrays (vals freq cnts sums squares : List Int) (maxv : Int) : Prop :=
  Zlength cnts=maxv+1 ∧ Zlength sums=maxv+1 ∧ Zlength squares=maxv+1 ∧
  (∀ i,0 ≤ i ∧ i < Zlength vals →
    Znth (Znth i vals 0) cnts 0=Znth i freq 0 ∧
    Znth (Znth i vals 0) sums 0=(Znth i vals 0*Znth i freq 0)%998244353 ∧
    Znth (Znth i vals 0) squares 0=(Znth i vals 0*Znth i vals 0*Znth i freq 0)%998244353) ∧
  (∀ v,0 ≤ v ∧ v ≤ maxv → v ∉ vals → Znth v cnts 0=0 ∧ Znth v sums 0=0 ∧ Znth v squares 0=0)
def Pre (vals freq : List Int) : Prop := vals.Nodup
noncomputable def Spec (vals freq : List Int) (out : Int) : Prop :=
  ∃ s ps f, ExpandedMultiset vals freq s ∧ AllSubsetPairs s ps ∧
    (∀ q,q ∈ ps → ValidSubsetPair s q (f q)) ∧ out=(ps.map f).sum%998244353
def pow_mod (b e : Int) : Int := Z.pow b e%998244353
def pool_closed_form (k S S2 : Int) : Int :=
  if k < 2 then 0 else
    (S2*Z.pow 2 (k-2)*(k-1)+(S*S-S2)*(Z.pow 2 (k-2)+(k-2)*Z.pow 2 (k-3)))%998244353
def expand : List Int → List Int → List Int
  | v::vs,f::fs => List.replicate f.toNat v++expand vs fs
  | _,_ => []
def sub_multisets : List Int → List (List Int)
  | [] => [[]]
  | x::t => (sub_multisets t).map (x::·)++sub_multisets t
def subset_weight (A : List Int) : Int := (Zlength A-1)*A.sum^2
def subset_weight_sum (P : List Int) : Int := ((sub_multisets P).map subset_weight).sum
def divisible_pool (s : List Int) (d : Int) : List Int := s.filter (fun x => decide (x%d=0))
def pool_weight (vals freq : List Int) (d : Int) : Int := subset_weight_sum (divisible_pool (expand vals freq) d)
def exact_gcd_weight (vals freq : List Int) (d : Int) : Int :=
  (((sub_multisets (expand vals freq)).filter (fun A => decide (A.foldr Z.gcd 0=d))).map subset_weight).sum
noncomputable def multiple_prefix_sum (l : List Int) (d u : Int) : Int :=
  SumLib.sum (fun i : Int => 1 ≤ i ∧ i < u+1) (fun i => Znth (i*d) l 0)
def PowmodState (b0 e0 b e r : Int) : Prop := pow_mod b0 e0=(r*pow_mod b e)%998244353
def AnsExactPrefix (vals freq : List Int) (maxv : Int) (anslist : List Int) (d : Int) : Prop :=
  ∀ w,d < w ∧ w ≤ maxv → Znth w anslist 0=exact_gcd_weight vals freq w%998244353
noncomputable def PoolAggregate (cnts sums squares : List Int) (d u k S S2 : Int) : Prop :=
  k=multiple_prefix_sum cnts d u ∧ S=multiple_prefix_sum sums d u%998244353 ∧
  S2=multiple_prefix_sum squares d u%998244353
noncomputable def PeelState (vals freq : List Int) (d u cur : Int) : Prop :=
  cur=(pool_weight vals freq d-SumLib.sum (fun i : Int => 2 ≤ i ∧ i < u+1)
    (fun i => exact_gcd_weight vals freq (i*d)))%998244353

theorem enumeration_sum (f : List Int → Int) (x : Int) (P : List Int) :
    ((sub_multisets (x::P)).map f).sum =
      ((sub_multisets P).map (fun A => f (x::A))).sum + ((sub_multisets P).map f).sum := by
  simp only[sub_multisets,List.map_append,List.sum_append,List.map_map,Function.comp_def]

theorem head_C (x : Int) (L : List (List Int)) :
    (L.map (fun A => Zlength (x::A))).sum = (L.map Zlength).sum+Zlength L := by
  induction L with
  | nil => rfl
  | cons A L ih =>
    simp only[List.map_cons,List.sum_cons,Zlength_cons] at ih ⊢
    rw[ih]
    ring

theorem head_S (x : Int) (L : List (List Int)) :
    (L.map (fun A => (x::A).sum)).sum = x*Zlength L+(L.map List.sum).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil];ring
  | cons A L ih =>
    simp only[List.map_cons,List.sum_cons,Zlength_cons] at ih ⊢
    rw[ih]
    ring

theorem head_U (x : Int) (L : List (List Int)) :
    (L.map (fun A => Zlength (x::A)*(x::A).sum)).sum =
      x*(L.map Zlength).sum+(L.map (fun A => Zlength A*A.sum)).sum+
        x*Zlength L+(L.map List.sum).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil];ring
  | cons A L ih =>
    simp only[List.map_cons,List.sum_cons,Zlength_cons] at ih ⊢
    rw[ih]
    ring

theorem head_Q (x : Int) (L : List (List Int)) :
    (L.map (fun A => (x::A).sum^2)).sum =
      x^2*Zlength L+2*x*(L.map List.sum).sum+(L.map (fun A => A.sum^2)).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil];ring
  | cons A L ih =>
    simp only[List.map_cons,List.sum_cons,Zlength_cons] at ih ⊢
    rw[ih]
    ring

theorem head_R (x : Int) (L : List (List Int)) :
    (L.map (fun A => Zlength (x::A)*(x::A).sum^2)).sum =
      x^2*(L.map Zlength).sum+2*x*(L.map (fun A => Zlength A*A.sum)).sum+
      (L.map (fun A => Zlength A*A.sum^2)).sum+x^2*Zlength L+
      2*x*(L.map List.sum).sum+(L.map (fun A => A.sum^2)).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil];ring
  | cons A L ih =>
    simp only[List.map_cons,List.sum_cons,Zlength_cons] at ih ⊢
    rw[ih]
    ring

theorem sub_multisets_count (P : List Int) : Zlength (sub_multisets P)=(2:Int)^P.length := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw[sub_multisets,Zlength_app]
    have hm : Zlength ((sub_multisets P).map (x::·))=Zlength (sub_multisets P) :=
      congrArg Int.ofNat (List.length_map _)
    rw[hm,ih,List.length_cons,pow_succ]
    ring

theorem sub_multisets_moments (P : List Int) :
    2*((sub_multisets P).map Zlength).sum=Zlength P*(2:Int)^P.length ∧
    2*((sub_multisets P).map List.sum).sum=(2:Int)^P.length*P.sum ∧
    4*((sub_multisets P).map (fun A => Zlength A*A.sum)).sum=(Zlength P+1)*(2:Int)^P.length*P.sum ∧
    4*((sub_multisets P).map (fun A => A.sum^2)).sum=(2:Int)^P.length*(P.sum^2+(P.map (fun x => x^2)).sum) ∧
    8*((sub_multisets P).map (fun A => Zlength A*A.sum^2)).sum=
      (2:Int)^P.length*(2*(Zlength P+1)*(P.map (fun x => x^2)).sum+
        (P.sum^2-(P.map (fun x => x^2)).sum)*(Zlength P+2)) := by
  induction P with
  | nil => decide
  | cons x P ih =>
    obtain ⟨ic,is,iu,iq,ir⟩:=ih
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw[enumeration_sum,head_C,sub_multisets_count,Zlength_cons,List.length_cons,pow_succ]
      linear_combination 2*ic
    · rw[enumeration_sum,head_S,sub_multisets_count,List.length_cons,pow_succ,List.sum_cons]
      linear_combination 2*is
    · rw[enumeration_sum,head_U,sub_multisets_count,Zlength_cons,List.length_cons,pow_succ,List.sum_cons]
      linear_combination 2*x*ic+2*iu+2*is
    · rw[enumeration_sum,head_Q,sub_multisets_count,List.length_cons,pow_succ,List.sum_cons,List.map_cons,List.sum_cons]
      linear_combination 4*x*is+2*iq
    · rw[enumeration_sum,head_R,sub_multisets_count,Zlength_cons,List.length_cons,pow_succ,List.sum_cons,List.map_cons,List.sum_cons]
      linear_combination 4*x^2*ic+4*x*iu+2*ir+8*x*is+2*iq

theorem weight_exact (P : List Int) :
    8*subset_weight_sum P=(2:Int)^P.length*
      (Zlength P*P.sum^2+(Zlength P-2)*(P.map (fun x => x^2)).sum) := by
  have hm : subset_weight_sum P=
      ((sub_multisets P).map (fun A => Zlength A*A.sum^2)).sum-
      ((sub_multisets P).map (fun A => A.sum^2)).sum := by
    unfold subset_weight_sum subset_weight
    generalize sub_multisets P=L
    induction L with
    | nil => rfl
    | cons A L ih => simp only[List.map_cons,List.sum_cons,ih];ring
  rw[hm]
  obtain ⟨_,_,_,hq,hr⟩:=sub_multisets_moments P
  linear_combination hr-2*hq


theorem pow_as_nat (a e : Int) (he : 0 ≤ e) : Z.pow a e=a^e.toNat := by
  cases e with
  | ofNat e => rfl
  | negSucc e => omega

theorem two_pow_shift2 (k : Int) (hk : 2 ≤ k) :
    8*Z.pow 2 (k-2)=2*Z.pow 2 k := by
  rw[pow_as_nat _ _ (by omega),pow_as_nat _ _ (by omega)]
  rw[show k.toNat=(k-2).toNat+2 by omega,pow_add]
  ring

theorem two_pow_shift3 (k : Int) (hk : 2 ≤ k) :
    8*(k-2)*Z.pow 2 (k-3)=(k-2)*Z.pow 2 k := by
  by_cases he : k=2
  · subst k;ring
  · rw[pow_as_nat _ _ (by omega),pow_as_nat _ _ (by omega)]
    rw[show k.toNat=(k-3).toNat+3 by omega,pow_add]
    ring

theorem pool_polynomial (k S S2 : Int) (hk : 2 ≤ k) :
    8*(S2*Z.pow 2 (k-2)*(k-1)+(S*S-S2)*(Z.pow 2 (k-2)+(k-2)*Z.pow 2 (k-3)))=
      Z.pow 2 k*(k*S^2+(k-2)*S2) := by
  have h2:=two_pow_shift2 k hk
  have h3:=two_pow_shift3 k hk
  linear_combination (S2*(k-1)+(S*S-S2))*h2+(S*S-S2)*h3

theorem pool_mod_congr (k S S2 : Int) :
    pool_closed_form k (S%998244353) (S2%998244353)=pool_closed_form k S S2 := by
  unfold pool_closed_form
  split
  · rfl
  · have hs : Int.ModEq 998244353 (S%998244353) S := Int.emod_emod _ _
    have hq : Int.ModEq 998244353 (S2%998244353) S2 := Int.emod_emod _ _
    have hpow : Int.ModEq 998244353 (Z.pow 2 (k-2)) (Z.pow 2 (k-2)) := rfl
    have hk : Int.ModEq 998244353 (k-1) (k-1) := rfl
    have hc : Int.ModEq 998244353 (Z.pow 2 (k-2)+(k-2)*Z.pow 2 (k-3))
        (Z.pow 2 (k-2)+(k-2)*Z.pow 2 (k-3)) := rfl
    exact ((hq.mul hpow).mul hk).add (((hs.mul hs).sub hq).mul hc)

theorem weight_small (P : List Int) (hP : Zlength P < 2) : subset_weight_sum P=0 := by
  cases P with
  | nil => rfl
  | cons x t =>
    cases t with
    | nil => simp only[subset_weight_sum,sub_multisets,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append,List.sum_cons,List.sum_nil,subset_weight,Zlength_cons,Zlength_nil];ring
    | cons y t => simp only[Zlength_cons] at hP;have := Zlength_nonneg t;omega

theorem weight_closed (P : List Int) :
    subset_weight_sum P%998244353=pool_closed_form (Zlength P) (P.sum%998244353)
      ((P.map (fun x => x^2)).sum%998244353) := by
  rw[pool_mod_congr]
  by_cases hP : Zlength P < 2
  · rw[weight_small P hP]
    unfold pool_closed_form
    rw[if_pos hP]
    rfl
  · have hk : 2 ≤ Zlength P := by omega
    have hp := pool_polynomial (Zlength P) P.sum (P.map (fun x => x^2)).sum hk
    have he := weight_exact P
    have hz : Z.pow 2 (Zlength P)=(2:Int)^P.length := rfl
    rw[hz] at hp
    have hraw : subset_weight_sum P=
        (P.map (fun x => x^2)).sum*Z.pow 2 (Zlength P-2)*(Zlength P-1)+
        (P.sum*P.sum-(P.map (fun x => x^2)).sum)*
          (Z.pow 2 (Zlength P-2)+(Zlength P-2)*Z.pow 2 (Zlength P-3)) := by
      nlinarith only[he,hp]
    rw[hraw]
    unfold pool_closed_form
    rw[if_neg hP]


def Bits (A : List Int) : Prop := ∀ x ∈ A, x=0 ∨ x=1
def bits : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (bits n).map (1::·)++(bits n).map (0::·)
def Below : List Int → List Int → Prop
  | [],[] => True
  | a::A,b::B => b ≤ a ∧ Below A B
  | _,_ => False
def dropMasks : List Int → List (List Int)
  | [] => []
  | a::A => (if a=1 then [0::A] else [])++(dropMasks A).map (a::·)
def DropOK (A B : List Int) : Prop :=
  A.length=B.length ∧ Bits B ∧ Below A B ∧ B.sum=A.sum-1

theorem bits_cons (a : Int) (A : List Int) : Bits (a::A) ↔ (a=0 ∨ a=1) ∧ Bits A := by
  unfold Bits
  simp only[List.mem_cons,forall_eq_or_imp]

theorem bits_mem (n : Nat) (A : List Int) : A ∈ bits n ↔ A.length=n ∧ Bits A := by
  induction n generalizing A with
  | zero =>
    simp only[bits,List.mem_singleton]
    constructor
    · intro he;subst A;exact ⟨rfl,fun _ h=>False.elim (List.not_mem_nil h)⟩
    · intro h;exact List.length_eq_zero_iff.mp h.1
  | succ n ih =>
    rw[bits,List.mem_append]
    constructor
    · rintro (ha|ha)
      · obtain ⟨B,hB,rfl⟩:=List.mem_map.mp ha
        have hb:=ih B |>.mp hB
        exact ⟨by rw[List.length_cons,hb.1],(bits_cons 1 B).mpr ⟨Or.inr rfl,hb.2⟩⟩
      · obtain ⟨B,hB,rfl⟩:=List.mem_map.mp ha
        have hb:=ih B |>.mp hB
        exact ⟨by rw[List.length_cons,hb.1],(bits_cons 0 B).mpr ⟨Or.inl rfl,hb.2⟩⟩
    · intro h
      cases A with
      | nil => simp only[List.length_nil] at h;omega
      | cons a A =>
        have ha:=(bits_cons a A).mp h.2
        have ht:A ∈ bits n:=(ih A).mpr ⟨by simp only[List.length_cons] at h;omega,ha.2⟩
        rcases ha.1 with rfl|rfl
        · exact Or.inr (List.mem_map.mpr ⟨A,ht,rfl⟩)
        · exact Or.inl (List.mem_map.mpr ⟨A,ht,rfl⟩)

theorem bits_nodup (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => exact List.nodup_singleton _
  | succ n ih =>
    rw[bits,List.nodup_append']
    refine ⟨ih.map (fun _ _ h=>List.cons.inj h |>.2),ih.map (fun _ _ h=>List.cons.inj h |>.2),?_⟩
    intro A h1 h0
    obtain ⟨B,hB,hBA⟩:=List.mem_map.mp h1
    obtain ⟨C,hC,hCA⟩:=List.mem_map.mp h0
    have he:=List.cons.inj (hBA.trans hCA.symm) |>.1
    omega

theorem below_refl (A : List Int) : Below A A := by
  induction A with
  | nil => trivial
  | cons a A ih => exact ⟨le_refl _,ih⟩

theorem below_length (A B : List Int) (h : Below A B) : A.length=B.length := by
  induction A generalizing B with
  | nil => cases B with | nil => rfl | cons b B => cases h
  | cons a A ih =>
    cases B with
    | nil => cases h
    | cons b B => exact congrArg Nat.succ (ih B h.2)

theorem below_sum (A B : List Int) (h : Below A B) : B.sum ≤ A.sum := by
  induction A generalizing B with
  | nil => cases B with | nil => exact le_refl _ | cons b B => cases h
  | cons a A ih =>
    cases B with
    | nil => cases h
    | cons b B => exact add_le_add h.1 (ih B h.2)

theorem below_equal (A B : List Int) (h : Below A B) (hs : B.sum=A.sum) : B=A := by
  induction A generalizing B with
  | nil => cases B with | nil => rfl | cons b B => cases h
  | cons a A ih =>
    cases B with
    | nil => cases h
    | cons b B =>
      have hb:=below_sum A B h.2
      simp only[List.sum_cons] at hs
      have he:b=a:=by have hh:=h.1;omega
      have ht:B=A:=ih B h.2 (by omega)
      rw[he,ht]

theorem drop_mem (A B : List Int) (hA : Bits A) : B ∈ dropMasks A ↔ DropOK A B := by
  induction A generalizing B with
  | nil =>
    constructor
    · intro h;cases h
    · intro h
      have hb:B=[]:=List.length_eq_zero_iff.mp h.1.symm
      rw[hb] at h
      have hh:=h.2.2.2
      contradiction
  | cons a A ih =>
    have ha:=(bits_cons a A).mp hA
    constructor
    · intro h
      rw[dropMasks,List.mem_append] at h
      rcases h with h|h
      · split at h
        · rename_i he
          obtain rfl:=List.mem_singleton.mp h
          subst a
          exact ⟨rfl,(bits_cons 0 A).mpr ⟨Or.inl rfl,ha.2⟩,
            ⟨by omega,below_refl A⟩,by simp only[List.sum_cons];omega⟩
        · cases h
      · obtain ⟨C,hC,rfl⟩:=List.mem_map.mp h
        have hc:=(ih C ha.2).mp hC
        exact ⟨congrArg Nat.succ hc.1,(bits_cons a C).mpr ⟨ha.1,hc.2.1⟩,
          ⟨le_refl _,hc.2.2.1⟩,by simp only[List.sum_cons];have hh:=hc.2.2.2;omega⟩
    · intro h
      cases B with
      | nil => have hl:=h.1;simp only[List.length_cons,List.length_nil] at hl;omega
      | cons b B =>
        have hb:=(bits_cons b B).mp h.2.1
        have hle:b ≤ a ∧ Below A B:=h.2.2.1
        have hs:=h.2.2.2
        simp only[List.sum_cons] at hs
        have hlen:A.length=B.length:=by have hh:=h.1;simp only[List.length_cons] at hh;omega
        rcases ha.1 with rfl|rfl <;> rcases hb.1 with rfl|rfl
        · have hB:B ∈ dropMasks A := (ih B ha.2).mpr ⟨hlen,hb.2,hle.2,by omega⟩
          exact List.mem_append_right _ (List.mem_map.mpr ⟨B,hB,rfl⟩)
        · have hh:=hle.1;omega
        · have he:B=A:=below_equal A B hle.2 (by omega)
          subst B
          exact List.mem_append_left _ (List.mem_singleton_self _)
        · have hB:B ∈ dropMasks A := (ih B ha.2).mpr ⟨hlen,hb.2,hle.2,by omega⟩
          exact List.mem_append_right _ (List.mem_map.mpr ⟨B,hB,rfl⟩)


theorem drop_nodup (A : List Int) (hA : Bits A) : (dropMasks A).Nodup := by
  induction A with
  | nil => exact List.nodup_nil
  | cons a A ih =>
    have ha:=(bits_cons a A).mp hA
    rcases ha.1 with rfl|rfl
    · rw[dropMasks,if_neg (by decide : (0:Int) ≠ 1),List.nil_append]
      exact (ih ha.2).map (fun _ _ h=>List.cons.inj h |>.2)
    · rw[dropMasks,if_pos rfl,List.singleton_append,List.nodup_cons]
      refine ⟨?_,(ih ha.2).map (fun _ _ h=>List.cons.inj h |>.2)⟩
      intro hm
      obtain ⟨B,hB,he⟩:=List.mem_map.mp hm
      have hh:=List.cons.inj he |>.1
      omega

theorem select_one (A s : List Int) (x : Int) : select (1::A) (x::s)=x::select A s := rfl
theorem select_zero (A s : List Int) (x : Int) : select (0::A) (x::s)=select A s := rfl

theorem select_length (A s : List Int) (hA : Bits A) (hl : A.length=s.length) :
    Zlength (select A s)=A.sum := by
  induction A generalizing s with
  | nil => cases s with | nil => rfl | cons x s => simp only[List.length_nil,List.length_cons] at hl;omega
  | cons a A ih =>
    cases s with
    | nil => simp only[List.length_nil,List.length_cons] at hl;omega
    | cons x s =>
      have ha:=(bits_cons a A).mp hA
      have hh:A.length=s.length:=by simp only[List.length_cons] at hl;omega
      rcases ha.1 with rfl|rfl
      · rw[select_zero,ih s ha.2 hh,List.sum_cons,Int.zero_add]
      · rw[select_one,Zlength_cons,ih s ha.2 hh,List.sum_cons];omega

theorem drop_count (A : List Int) (hA : Bits A) : Zlength (dropMasks A)=A.sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha:=(bits_cons a A).mp hA
    have hm (x : Int) : Zlength ((dropMasks A).map (x::·))=Zlength (dropMasks A) :=
      congrArg Int.ofNat (List.length_map _)
    rcases ha.1 with rfl|rfl
    · rw[dropMasks,if_neg (by decide : (0:Int) ≠ 1),List.nil_append,hm,ih ha.2,List.sum_cons,Int.zero_add]
    · rw[dropMasks,if_pos rfl,List.singleton_append,Zlength_cons,hm,ih ha.2,List.sum_cons];omega

theorem sum_add_const {α : Type} (L : List α) (f : α → Int) (c : Int) :
    (L.map (fun a=>c+f a)).sum=c*Zlength L+(L.map f).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,Zlength_nil];ring
  | cons a L ih => simp only[List.map_cons,List.sum_cons,ih,Zlength_cons];ring

theorem drop_selected_sum (A s : List Int) (hA : Bits A) (hl : A.length=s.length) :
    ((dropMasks A).map (fun B=>(select B s).sum)).sum =
      (Zlength (select A s)-1)*(select A s).sum := by
  induction A generalizing s with
  | nil =>
    cases s with
    | nil => rfl
    | cons x s => simp only[List.length_nil,List.length_cons] at hl;omega
  | cons a A ih =>
    cases s with
    | nil => simp only[List.length_nil,List.length_cons] at hl;omega
    | cons x s =>
      have ha:=(bits_cons a A).mp hA
      have hh:A.length=s.length:=by simp only[List.length_cons] at hl;omega
      have ht:=ih s ha.2 hh
      rcases ha.1 with rfl|rfl
      · rw[dropMasks,if_neg (by decide : (0:Int) ≠ 1),List.nil_append,List.map_map]
        simp only[Function.comp_def,select_zero]
        exact ht
      · rw[dropMasks,if_pos rfl,List.singleton_append,List.map_cons,List.sum_cons,List.map_map]
        simp only[Function.comp_def,select_zero,select_one,List.sum_cons,Zlength_cons]
        rw[sum_add_const,drop_count A ha.2,ht,←select_length A s ha.2 hh]
        ring

theorem bits_selected (s : List Int) : (bits s.length).map (fun A=>select A s)=sub_multisets s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw[List.length_cons,bits,List.map_append,List.map_map,List.map_map]
    simp only[Function.comp_def,select_one,select_zero]
    have hm:=congrArg (List.map (x::·)) ih
    simp only[List.map_map,Function.comp_def] at hm
    rw[hm,ih]
    rfl

theorem below_index (A B : List Int) : Below A B ↔
    A.length=B.length ∧ ∀ i,0 ≤ i ∧ i < Zlength A → Znth i B 0 ≤ Znth i A 0 := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => exact ⟨fun _=>⟨rfl,fun i hi=>by simp only[Zlength_nil] at hi;omega⟩,fun _=>True.intro⟩
    | cons b B => simp only[Below,false_iff,List.length_nil,List.length_cons];intro h;omega
  | cons a A ih =>
    cases B with
    | nil => simp only[Below,false_iff,List.length_nil,List.length_cons];intro h;omega
    | cons b B =>
      constructor
      · intro h
        have ht:=(ih B).mp h.2
        refine ⟨congrArg Nat.succ ht.1,?_⟩
        intro i hi
        by_cases he : i=0
        · subst i;exact h.1
        · rw[Znth_cons 0 i b B (by omega),Znth_cons 0 i a A (by omega)]
          exact ht.2 (i-1) (by simp only[Zlength_cons] at hi;omega)
      · intro h
        refine ⟨h.2 0 ⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg A;omega⟩,(ih B).mpr ⟨?_,?_⟩⟩
        · simp only[List.length_cons] at h;omega
        · intro i hi
          have ht:=h.2 (i+1) ⟨by omega,by rw[Zlength_cons];omega⟩
          rw[Znth_cons 0 (i+1) b B (by omega),Znth_cons 0 (i+1) a A (by omega),Int.add_sub_cancel] at ht
          exact ht



def pairRow (s A : List Int) : List (List Int × List Int) :=
  if (select A s).foldr Z.gcd 0=1 then (dropMasks A).map (fun B=>(A,B)) else []
def pairs (s : List Int) : List (List Int × List Int) := (bits s.length).flatMap (pairRow s)
def pairTerm (s : List Int) (q : List Int × List Int) : Int := (select q.1 s).sum*(select q.2 s).sum

theorem row_mem (s A : List Int) (q : List Int × List Int) :
    q ∈ pairRow s A ↔ q.1=A ∧ q.2 ∈ dropMasks A ∧ (select A s).foldr Z.gcd 0=1 := by
  unfold pairRow
  split
  · rename_i hg
    simp only[List.mem_map,hg,and_true]
    constructor
    · rintro ⟨B,hB,rfl⟩;exact ⟨rfl,hB⟩
    · rintro ⟨he,hB⟩;exact ⟨q.2,hB,by exact Prod.ext he.symm rfl⟩
  · rename_i hg
    simp only[List.not_mem_nil,hg,and_false]

theorem valid_iff (s A B : List Int) (term : Int) :
    ValidSubsetPair s (A,B) term ↔ A ∈ bits s.length ∧ B ∈ dropMasks A ∧
      (select A s).foldr Z.gcd 0=1 ∧ term=pairTerm s (A,B) := by
  constructor
  · rintro ⟨hA,hB,ha,hb,hle,hs,⟨g,hg,hg1⟩,ht⟩
    have ba : Bits A := List.forall_iff_forall_mem.mp ha
    have bb : Bits B := List.forall_iff_forall_mem.mp hb
    have hla : A.length=s.length := by simp only[Zlength,Int.ofNat_eq_coe] at hA;omega
    have hlb : B.length=s.length := by simp only[Zlength,Int.ofNat_eq_coe] at hB;omega
    refine ⟨(bits_mem s.length A).mpr ⟨hla,ba⟩,(drop_mem A B ba).mpr ⟨by omega,bb,?_,hs⟩,?_,ht⟩
    · apply (below_index A B).mpr
      exact ⟨by omega,fun i hi=>hle i (by rw[hA] at hi;exact hi)⟩
    · exact hg.2.2.symm.trans hg1
  · rintro ⟨ha,hb,hg,ht⟩
    have hba:=(bits_mem s.length A).mp ha
    have hbb:=(drop_mem A B hba.2).mp hb
    have hA : Zlength A=Zlength s := congrArg Int.ofNat hba.1
    have hB : Zlength B=Zlength s := congrArg Int.ofNat (hbb.1.symm.trans hba.1)
    refine ⟨hA,hB,List.forall_iff_forall_mem.mpr hba.2,List.forall_iff_forall_mem.mpr hbb.2.1,?_,hbb.2.2.2,?_,ht⟩
    · intro i hi
      exact ((below_index A B).mp hbb.2.2.1).2 i (by rw[hA];exact hi)
    · refine ⟨1,⟨by omega,?_,hg.symm⟩,rfl⟩
      intro he
      rw[he] at hg
      change (0:Int)=1 at hg
      omega

theorem pairs_mem (s : List Int) (q : List Int × List Int) :
    q ∈ pairs s ↔ ValidSubsetPair s q (pairTerm s q) := by
  cases q with
  | mk A B =>
    rw[valid_iff]
    simp only[pairs,List.mem_flatMap,row_mem,true_and,and_true]
    constructor
    · rintro ⟨C,hC,he,hB,hg⟩;subst C;exact ⟨hC,hB,hg⟩
    · rintro ⟨hA,hB,hg⟩;exact ⟨A,hA,rfl,hB,hg⟩

theorem pairs_nodup (s : List Int) : (pairs s).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro A hA
    unfold pairRow
    split
    · exact (drop_nodup A ((bits_mem s.length A).mp hA).2).map
        (fun B C he=>Prod.mk.inj he |>.2)
    · exact List.nodup_nil
  · apply (bits_nodup s.length).imp
    intro A B hne q hqA hqB
    have ha:=(row_mem s A q).mp hqA
    have hb:=(row_mem s B q).mp hqB
    exact hne (ha.1.symm.trans hb.1)

theorem pairs_all (s : List Int) : AllSubsetPairs s (pairs s) := by
  refine ⟨pairs_nodup s,?_⟩
  intro q
  constructor
  · intro h;exact ⟨pairTerm s q,(pairs_mem s q).mp h⟩
  · rintro ⟨term,h⟩
    cases q with
    | mk A B =>
      have hh:=(valid_iff s A B term).mp h
      apply (pairs_mem s (A,B)).mpr
      exact (valid_iff s A B (pairTerm s (A,B))).mpr ⟨hh.1,hh.2.1,hh.2.2.1,rfl⟩

theorem sum_scale {α : Type} (L : List α) (f : α → Int) (c : Int) :
    (L.map (fun a=>c*f a)).sum=c*(L.map f).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil];ring
  | cons a L ih => simp only[List.map_cons,List.sum_cons,ih];ring

theorem sum_flatMap {α β : Type} (L : List α) (f : α → List β) (g : β → Int) :
    ((L.flatMap f).map g).sum=(L.map (fun a=>((f a).map g).sum)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only[List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]

theorem sum_filter {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    ((L.filter p).map f).sum=(L.map (fun a=>if p a then f a else 0)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw[List.filter_cons]
    split <;> rename_i h <;> simp only[List.map_cons,List.sum_cons,ih,h,Bool.false_eq_true,if_true,if_false,Int.zero_add]

theorem pairs_sum (s : List Int) :
    ((pairs s).map (pairTerm s)).sum =
      (((sub_multisets s).filter (fun A=>decide (A.foldr Z.gcd 0=1))).map subset_weight).sum := by
  rw[pairs,sum_flatMap]
  have hm : (bits s.length).map (fun A=>((pairRow s A).map (pairTerm s)).sum) =
      (bits s.length).map (fun A=>if (select A s).foldr Z.gcd 0=1 then subset_weight (select A s) else 0) := by
    apply List.map_congr_left
    intro A hA
    have ha:=(bits_mem s.length A).mp hA
    unfold pairRow
    split
    · rename_i hg
      rw[List.map_map]
      simp only[Function.comp_def,pairTerm]
      rw[sum_scale,drop_selected_sum A s ha.2 ha.1]
      unfold subset_weight
      ring
    · rename_i hg
      simp only[List.map_nil,List.sum_nil,if_neg hg]
  rw[hm,sum_filter,←bits_selected s,List.map_map]
  simp only[Function.comp_def,decide_eq_true_eq]


theorem fold_map_sum {α : Type} (L : List α) (f : α → Int) :
    L.foldr (fun x acc=>f x+acc) 0=(L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only[List.foldr_cons,List.map_cons,List.sum_cons,ih]

theorem restricted_count (s : List Int) (v : Int) :
    SumLib.sum (fun j : Int=>(0 ≤ j ∧ j < Zlength s) ∧ Znth j s 0=v) (fun _=>1) =
      (s.map (fun x=>if x=v then (1:Int) else 0)).sum := by
  rw[show (s.map (fun x=>if x=v then (1:Int) else 0)).sum =
    SumLib.sum (fun j : Int=>0 ≤ j ∧ j < Zlength s) (fun j=>if Znth j s 0=v then 1 else 0) from
    list_sum_map_as_Z_range_sum 0 _ s]
  unfold SumLib.sum
  rw[fold_map_sum,fold_map_sum]
  simp only[SumLib.enum,SumLib.finite_Z_range',SumLib.finite_Z_range]
  rw[sum_filter]
  simp only[decide_eq_true_eq]

theorem expand_mem (vals freq : List Int) (x : Int) (hx : x ∈ expand vals freq) : x ∈ vals := by
  induction vals generalizing freq with
  | nil => cases hx
  | cons v vs ih =>
    cases freq with
    | nil => cases hx
    | cons f fs =>
      rcases List.mem_append.mp hx with hr|ht
      · exact List.mem_cons.mpr (Or.inl (List.mem_replicate.mp hr).2)
      · exact List.mem_cons.mpr (Or.inr (ih fs ht))

theorem expand_length (vals freq : List Int) (hl : vals.length=freq.length)
    (hf : ∀ f ∈ freq,0 ≤ f) : Zlength (expand vals freq)=freq.sum := by
  induction vals generalizing freq with
  | nil => have he : freq=[] := List.length_eq_zero_iff.mp hl.symm;subst freq;rfl
  | cons v vs ih =>
    cases freq with
    | nil => simp only[List.length_cons,List.length_nil] at hl;omega
    | cons f fs =>
      rw[expand,Zlength_app,show Zlength (List.replicate f.toNat v)=f by
        simp only[Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg (hf f (List.mem_cons.mpr (Or.inl rfl)))]]
      rw[ih fs (by simp only[List.length_cons] at hl;omega) (fun x hx=>hf x (List.mem_cons.mpr (Or.inr hx))),List.sum_cons]

theorem expand_weight (vals freq : List Int) (f : Int → Int)
    (hf : ∀ n ∈ freq,0 ≤ n) :
    ((expand vals freq).map f).sum=((vals.zip freq).map (fun q=>q.2*f q.1)).sum := by
  induction vals generalizing freq with
  | nil => rfl
  | cons v vs ih =>
    cases freq with
    | nil => rfl
    | cons n ns =>
      simp only[expand,List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,
        List.zip_cons_cons,List.map_cons,List.sum_cons,nsmul_eq_mul]
      rw[Int.toNat_of_nonneg (hf n (List.mem_cons.mpr (Or.inl rfl))),
        ih ns (fun x hx=>hf x (List.mem_cons.mpr (Or.inr hx)))]

theorem count_absent (L : List Int) (v : Int) (hv : v ∉ L) :
    (L.map (fun x=>if x=v then (1:Int) else 0)).sum=0 := by
  have he : L.map (fun x=>if x=v then (1:Int) else 0)=L.map (fun _=>0) := by
    apply List.map_congr_left
    intro x hx
    exact if_neg (show x ≠ v from fun he=>hv (he ▸ hx))
  rw[he,List.map_const',List.sum_replicate]
  simp only[nsmul_zero]

theorem expand_count (vals freq : List Int) (hn : vals.Nodup) (hl : vals.length=freq.length)
    (hf : ∀ n ∈ freq,0 ≤ n) (i : Int) (hi : 0 ≤ i ∧ i < Zlength vals) :
    ((expand vals freq).map (fun x=>if x=Znth i vals 0 then (1:Int) else 0)).sum=Znth i freq 0 := by
  induction vals generalizing freq i with
  | nil => simp only[Zlength_nil] at hi;omega
  | cons v vs ih =>
    cases freq with
    | nil => simp only[List.length_cons,List.length_nil] at hl;omega
    | cons n ns =>
      have hn':=List.nodup_cons.mp hn
      have hf' : ∀ x ∈ ns,0 ≤ x := fun x hx=>hf x (List.mem_cons.mpr (Or.inr hx))
      have hl' : vs.length=ns.length := by simp only[List.length_cons] at hl;omega
      by_cases hz : i=0
      · subst i
        rw[Znth0_cons,Znth0_cons,expand,List.map_append,List.sum_append,List.map_replicate]
        simp only[ite_true,List.sum_replicate,nsmul_eq_mul,Int.mul_one]
        rw[Int.toNat_of_nonneg (hf n (List.mem_cons.mpr (Or.inl rfl))),
          count_absent _ v (fun h=>hn'.1 (expand_mem vs ns v h)),Int.add_zero]
      · have hi' : 0 ≤ i-1 ∧ i-1 < Zlength vs := by rw[Zlength_cons] at hi;omega
        have hm : Znth (i-1) vs 0 ∈ vs :=
          Znth_In_Zlength vs 0 (i-1) hi'
        have he : v ≠ Znth (i-1) vs 0 := fun he=>hn'.1 (he ▸ hm)
        rw[Znth_cons 0 i v vs (by omega),Znth_cons 0 i n ns (by omega),expand,
          List.map_append,List.sum_append,List.map_replicate,if_neg he,List.sum_replicate,nsmul_zero,Int.zero_add]
        exact ih ns hn'.2 hl' hf' (i-1) hi'

theorem expanded (vals freq : List Int) (hn : vals.Nodup) (hl : vals.length=freq.length)
    (hf : ∀ n ∈ freq,0 ≤ n) : ExpandedMultiset vals freq (expand vals freq) := by
  refine ⟨expand_length vals freq hl hf,List.forall_iff_forall_mem.mpr (expand_mem vals freq),?_⟩
  intro i hi
  rw[restricted_count]
  exact expand_count vals freq hn hl hf i hi

theorem solver_spec (vals freq : List Int) (out : Int) (hn : vals.Nodup)
    (hl : vals.length=freq.length) (hf : ∀ n ∈ freq,0 ≤ n)
    (ho : out=exact_gcd_weight vals freq 1%998244353) : Spec vals freq out := by
  refine ⟨expand vals freq,pairs (expand vals freq),pairTerm (expand vals freq),
    expanded vals freq hn hl hf,pairs_all _,fun q h=>(pairs_mem _ q).mp h,?_⟩
  rw[pairs_sum]
  exact ho

theorem sub_mem (s A : List Int) (ha : A ∈ sub_multisets s) (x : Int) (hx : x ∈ A) : x ∈ s := by
  induction s generalizing A with
  | nil => have he : A=[] := List.mem_singleton.mp ha;subst A;cases hx
  | cons y s ih =>
    rcases List.mem_append.mp ha with hh|ht
    · obtain ⟨B,hB,rfl⟩:=List.mem_map.mp hh
      rcases List.mem_cons.mp hx with he|hb
      · exact List.mem_cons.mpr (Or.inl he)
      · exact List.mem_cons.mpr (Or.inr (ih B hB hb))
    · exact List.mem_cons.mpr (Or.inr (ih A ht hx))

theorem gcd_divides (A : List Int) (x : Int) (hx : x ∈ A) : A.foldr Z.gcd 0 ∣ x := by
  induction A with
  | nil => cases hx
  | cons a A ih =>
    rcases List.mem_cons.mp hx with he|ht
    · subst x;exact Int.gcd_dvd_left a _
    · exact dvd_trans (Int.gcd_dvd_right a _) (ih ht)

theorem divides_gcd (A : List Int) (d : Int) (hd : 0 ≤ d) (h : ∀ x ∈ A,d ∣ x) : d ∣ A.foldr Z.gcd 0 := by
  induction A with
  | nil => exact dvd_zero d
  | cons a A ih =>
    have ha:=h a (List.mem_cons.mpr (Or.inl rfl))
    have ht:=ih (fun x hx=>h x (List.mem_cons.mpr (Or.inr hx)))
    have hh:=Int.dvd_gcd (c:=d.toNat) (by simpa only[Int.toNat_of_nonneg hd] using ha)
      (by simpa only[Int.toNat_of_nonneg hd] using ht)
    have hcast : (d.toNat:Int) ∣ (Int.gcd a (A.foldr Z.gcd 0):Int) := Int.natCast_dvd_natCast.mpr hh
    simpa only[Int.toNat_of_nonneg hd] using hcast

theorem gcd_positive (A : List Int) (hne : A ≠ []) (h : ∀ x ∈ A,1 ≤ x) : 1 ≤ A.foldr Z.gcd 0 := by
  cases A with
  | nil => exact False.elim (hne rfl)
  | cons a A =>
    have ha:=h a (List.mem_cons.mpr (Or.inl rfl))
    have hg:=Int.gcd_pos_of_ne_zero_left (A.foldr Z.gcd 0) (show a ≠ 0 by omega)
    change 1 ≤ (Int.gcd a (A.foldr Z.gcd 0):Int)
    omega

theorem filter_subsets (p : Int → Bool) (s : List Int) (q : List Int → Bool) (f : List Int → Int)
    (h : ∀ A,q A=true → ∀ x ∈ A,p x=true) :
    (((sub_multisets (s.filter p)).filter q).map f).sum=
      (((sub_multisets s).filter q).map f).sum := by
  induction s generalizing q f with
  | nil => rfl
  | cons x s ih =>
    have ht : ∀ A,q (x::A)=true → ∀ y ∈ A,p y=true :=
      fun A ha y hy=>h (x::A) ha y (List.mem_cons.mpr (Or.inr hy))
    by_cases hp : p x=true
    · simp only[List.filter_cons,hp,if_true,sub_multisets,List.filter_append,List.map_append,List.sum_append,
        List.filter_map,List.map_map,Function.comp_def]
      rw[ih (fun A=>q (x::A)) (fun A=>f (x::A)) ht,ih q f h]
    · have hq : ∀ A,q (x::A)=false := by
        intro A
        cases he : q (x::A) with
        | false => rfl
        | true => exact False.elim (hp (h (x::A) he x (List.mem_cons.mpr (Or.inl rfl))))
      simp only[List.filter_cons,hp,if_false,sub_multisets,List.filter_append,List.map_append,List.sum_append,
        List.filter_map,Function.comp_def,hq,List.filter_false,List.map_nil,List.sum_nil,Int.zero_add]
      exact ih q f h

theorem range_one (lo hi k : Int) (f : Int → Int) (hk : lo ≤ k ∧ k < hi)
    (hz : ∀ i,lo ≤ i ∧ i < hi → i ≠ k → f i=0) :
    SumLib.sum (fun i : Int=>lo ≤ i ∧ i < hi) f=f k := by
  rw[sum_Z_range_split lo k hi f (by omega),sum_Z_range_cons k hi f hk.2]
  have hleft : SumLib.sum (fun i : Int=>lo ≤ i ∧ i < k) f=0 := by
    apply sum_Z_range_eq_zero
    intro i hi';exact hz i ⟨hi'.1,by omega⟩ (by omega)
  have hright : SumLib.sum (fun i : Int=>k+1 ≤ i ∧ i < hi) f=0 := by
    apply sum_Z_range_eq_zero
    intro i hi';exact hz i ⟨by omega,hi'.2⟩ (by omega)
  rw[hleft,hright,Int.add_zero,Int.zero_add]

theorem partition_gcd (f : List Int → Int) (d u : Int) (L : List (List Int))
    (hd : 1 ≤ d) (hu : 0 ≤ u)
    (h : ∀ A ∈ L,(∃ i,(1 ≤ i ∧ i ≤ u) ∧ A.foldr Z.gcd 0=i*d) ∨ f A=0) :
    (L.map f).sum=SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1)
      (fun i=>((L.filter (fun A=>decide (A.foldr Z.gcd 0=i*d))).map f).sum) := by
  induction L with
  | nil => exact (sum_Z_range_eq_zero _ _ _ (fun _ _=>rfl)).symm
  | cons A L ih =>
    rw[List.map_cons,List.sum_cons,ih (fun B hb=>h B (List.mem_cons.mpr (Or.inr hb)))]
    have he : SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1)
        (fun i=>(((A::L).filter (fun B=>decide (B.foldr Z.gcd 0=i*d))).map f).sum)=
      SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1) (fun i=>if A.foldr Z.gcd 0=i*d then f A else 0)+
      SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1) (fun i=>((L.filter (fun B=>decide (B.foldr Z.gcd 0=i*d))).map f).sum) := by
      rw[←sum_Z_range_add]
      apply sum_Z_range_ext
      intro i hi
      by_cases hg : A.foldr Z.gcd 0=i*d <;>
        simp only[List.filter_cons,decide_eq_true_eq,hg,if_true,if_false,List.map_cons,List.sum_cons,Int.zero_add]
    rw[he]
    congr 1
    rcases h A (List.mem_cons.mpr (Or.inl rfl)) with ⟨k,hk,hg⟩|hz
    · rw[range_one 1 (u+1) k _ ⟨hk.1,by omega⟩]
      · rw[if_pos hg]
      · intro i hi hne
        apply if_neg
        intro he
        have hi' : i=k := by nlinarith only[he,hg,hd]
        exact hne hi'
    · rw[hz]
      symm
      apply sum_Z_range_eq_zero
      intro i hi
      split <;> rfl

theorem pool_partition (vals freq : List Int) (d u maxv : Int)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hlo : u*d ≤ maxv) (hhi : maxv < (u+1)*d)
    (hv : ∀ x ∈ vals,1 ≤ x ∧ x ≤ maxv) :
    pool_weight vals freq d=SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1)
      (fun i=>exact_gcd_weight vals freq (i*d)) := by
  unfold pool_weight subset_weight_sum divisible_pool
  rw[partition_gcd subset_weight d u _ hd hu]
  · apply sum_Z_range_ext
    intro i hi
    apply filter_subsets
    intro A ha x hx
    have hg : A.foldr Z.gcd 0=i*d := of_decide_eq_true ha
    apply decide_eq_true
    apply Int.emod_eq_zero_of_dvd
    apply dvd_trans (show d ∣ A.foldr Z.gcd 0 by rw[hg];exact dvd_mul_left d i)
    exact gcd_divides A x hx
  · intro A ha
    have hm : ∀ x ∈ A,(1 ≤ x ∧ x ≤ maxv) ∧ d ∣ x := by
      intro x hx
      have hh:=List.mem_filter.mp (sub_mem _ A ha x hx)
      exact ⟨hv x (expand_mem vals freq x hh.1),Int.dvd_of_emod_eq_zero (of_decide_eq_true hh.2)⟩
    cases A with
    | nil => right;rfl
    | cons a A =>
      left
      have hpos:=gcd_positive (a::A) (by intro he;cases he) (fun x hx=>(hm x hx).1.1)
      have ha':=hm a (List.mem_cons.mpr (Or.inl rfl))
      have hle : (a::A).foldr Z.gcd 0 ≤ a := Int.le_of_dvd (by omega) (gcd_divides _ a (List.mem_cons.mpr (Or.inl rfl)))
      obtain ⟨k,hk⟩:=divides_gcd (a::A) d (by omega) (fun x hx=>(hm x hx).2)
      refine ⟨k,⟨?_,?_⟩,?_⟩
      · nlinarith only[hpos,hk,hd]
      · nlinarith only[hle,ha'.1.2,hhi,hk,hd]
      · nlinarith only[hk]

theorem nth_injective (L : List Int) (hn : L.Nodup) (i j : Int)
    (hi : 0 ≤ i ∧ i < Zlength L) (hj : 0 ≤ j ∧ j < Zlength L)
    (he : Znth i L 0=Znth j L 0) : i=j := by
  simp only[Zlength,Int.ofNat_eq_coe] at hi hj
  have hi' : i.toNat < L.length := by omega
  have hj' : j.toNat < L.length := by omega
  simp only[Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj',Option.getD_some] at he
  have hh:=hn.getElem_inj_iff.mp he
  omega

theorem mem_index (L : List Int) (x : Int) (hx : x ∈ L) :
    ∃ i,(0 ≤ i ∧ i < Zlength L) ∧ Znth i L 0=x := by
  induction L with
  | nil => cases hx
  | cons y L ih =>
    rcases List.mem_cons.mp hx with he|hy
    · subst x
      exact ⟨0,⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg L;omega⟩,Znth0_cons 0 y L⟩
    · obtain ⟨i,hi,hv⟩:=ih hy
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons 0 (i+1) y L (by omega),Int.add_sub_cancel];exact hv

theorem table_entry (T : Int → Int → Int) (tab vals freq : List Int) (m maxv : Int)
    (hn : vals.Nodup) (hm : 0 ≤ m ∧ m ≤ maxv)
    (ht : ∀ i,0 ≤ i ∧ i < Zlength vals → Znth (Znth i vals 0) tab 0=T (Znth i vals 0) (Znth i freq 0))
    (hz : ∀ v,0 ≤ v ∧ v ≤ maxv → v ∉ vals → Znth v tab 0=0) :
    Znth m tab 0=SumLib.sum (fun i : Int=>0 ≤ i ∧ i < Zlength vals)
      (fun i=>if Znth i vals 0=m then T (Znth i vals 0) (Znth i freq 0) else 0) := by
  by_cases hmem : m ∈ vals
  · obtain ⟨k,hk,hv⟩:=mem_index vals m hmem
    rw[range_one 0 (Zlength vals) k _ hk]
    · rw[if_pos hv,←hv];exact ht k hk
    · intro i hi hne
      apply if_neg
      intro he
      exact hne (nth_injective vals hn i k hi hk (he.trans hv.symm))
  · rw[hz m hm hmem]
    symm
    apply sum_Z_range_eq_zero
    intro i hi
    apply if_neg
    intro he
    exact hmem (he ▸ Znth_In_Zlength vals 0 i hi)

theorem sum_exchange {α β : Type} (L : List α) (M : List β) (f : α → β → Int) :
    (L.map (fun x=>(M.map (f x)).sum)).sum=(M.map (fun y=>(L.map (fun x=>f x y)).sum)).sum := by
  induction L with
  | nil => simp only[List.map_nil,List.sum_nil,List.map_const',List.sum_replicate,nsmul_zero]
  | cons x L ih =>
    simp only[List.map_cons,List.sum_cons]
    rw[ih]
    clear ih
    induction M with
    | nil => rfl
    | cons y M ihM => simp only[List.map_cons,List.sum_cons] at ihM ⊢;omega

theorem range_exchange (a b c d : Int) (f : Int → Int → Int) :
    SumLib.sum (fun i : Int=>a ≤ i ∧ i < b) (fun i=>SumLib.sum (fun j : Int=>c ≤ j ∧ j < d) (f i))=
    SumLib.sum (fun j : Int=>c ≤ j ∧ j < d) (fun j=>SumLib.sum (fun i : Int=>a ≤ i ∧ i < b) (fun i=>f i j)) := by
  simp only[SumLib.sum,fold_map_sum]
  exact sum_exchange _ _ f

theorem table_multiples (T : Int → Int → Int) (tab vals freq : List Int) (d u maxv : Int)
    (hn : vals.Nodup) (hl : Zlength freq=Zlength vals)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hlo : u*d ≤ maxv) (hhi : maxv < (u+1)*d)
    (hv : ∀ i,0 ≤ i ∧ i < Zlength vals → 1 ≤ Znth i vals 0 ∧ Znth i vals 0 ≤ maxv)
    (ht : ∀ i,0 ≤ i ∧ i < Zlength vals → Znth (Znth i vals 0) tab 0=T (Znth i vals 0) (Znth i freq 0))
    (hz : ∀ v,0 ≤ v ∧ v ≤ maxv → v ∉ vals → Znth v tab 0=0) :
    multiple_prefix_sum tab d u=((vals.zip freq).map (fun q=>if q.1%d=0 then T q.1 q.2 else 0)).sum := by
  rw[show ((vals.zip freq).map (fun q=>if q.1%d=0 then T q.1 q.2 else 0)).sum=
      SumLib.sum (fun i : Int=>0 ≤ i ∧ i < Zlength vals)
        (fun i=>if Znth i vals 0%d=0 then T (Znth i vals 0) (Znth i freq 0) else 0) by
    have hh:=list_sum_map_combine_as_Z_range_sum 0 0 (fun v n=>if v%d=0 then T v n else 0) vals freq
    simp only[SumLib.sum,SumLib.enum,SumLib.finite_Z_range] at hh ⊢
    rw[hl,min_self] at hh
    exact hh]
  unfold multiple_prefix_sum
  trans SumLib.sum (fun i : Int=>1 ≤ i ∧ i < u+1)
    (fun i=>SumLib.sum (fun j : Int=>0 ≤ j ∧ j < Zlength vals)
      (fun j=>if Znth j vals 0=i*d then T (Znth j vals 0) (Znth j freq 0) else 0))
  · apply sum_Z_range_ext
    intro i hi
    apply table_entry T tab vals freq (i*d) maxv hn ⟨by nlinarith only[hi.1,hd],by nlinarith only[hi.2,hlo,hd]⟩ ht hz
  rw[range_exchange]
  apply sum_Z_range_ext
  intro j hj
  have hvj:=hv j hj
  by_cases hm : Znth j vals 0%d=0
  · rw[if_pos hm]
    obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero hm
    have hk' : Znth j vals 0=k*d := by nlinarith only[hk]
    rw[range_one 1 (u+1) k _ ⟨by nlinarith only[hvj.1,hk,hd],by nlinarith only[hvj.2,hhi,hk,hd]⟩]
    · rw[if_pos hk']
    · intro i hi hne
      apply if_neg
      intro he
      exact hne (by nlinarith only[he,hk,hd])
  · rw[if_neg hm]
    apply sum_Z_range_eq_zero
    intro i hi
    apply if_neg
    intro he
    apply hm
    rw[he,Int.mul_emod_left]

theorem pool_expand_sum (vals freq : List Int) (d : Int) (f : Int → Int)
    (hf : ∀ n ∈ freq,0 ≤ n) :
    ((divisible_pool (expand vals freq) d).map f).sum=
      ((vals.zip freq).map (fun q=>if q.1%d=0 then f q.1*q.2 else 0)).sum := by
  rw[divisible_pool,sum_filter,expand_weight vals freq _ hf]
  congr 1
  apply List.map_congr_left
  intro q hq
  simp only[decide_eq_true_eq]
  split <;> ring

theorem map_mod_congr {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ a,(f a)%998244353=(g a)%998244353) :
    (L.map f).sum%998244353=(L.map g).sum%998244353 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only[List.map_cons,List.sum_cons]
    rw[Int.add_emod (f a),Int.add_emod (g a),h a,ih]

theorem length_sum (L : List Int) : Zlength L=(L.map (fun _=>(1:Int))).sum := by
  simp only[List.map_const',List.sum_replicate,nsmul_eq_mul,Int.mul_one,Zlength,Int.ofNat_eq_coe]

theorem pool_aggregate (vals freq cnts sums squares : List Int) (d u maxv : Int)
    (hn : vals.Nodup) (hl : Zlength freq=Zlength vals)
    (ha : aggregate_arrays vals freq cnts sums squares maxv)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hlo : u*d ≤ maxv) (hhi : maxv < (u+1)*d)
    (hv : ∀ i,0 ≤ i ∧ i < Zlength vals → 1 ≤ Znth i vals 0 ∧ Znth i vals 0 ≤ maxv)
    (hf : ∀ n ∈ freq,0 ≤ n) :
    multiple_prefix_sum cnts d u=Zlength (divisible_pool (expand vals freq) d) ∧
    multiple_prefix_sum sums d u%998244353=(divisible_pool (expand vals freq) d).sum%998244353 ∧
    multiple_prefix_sum squares d u%998244353=((divisible_pool (expand vals freq) d).map (fun x=>x*x)).sum%998244353 := by
  obtain ⟨_,_,_,he,hz⟩:=ha
  constructor
  · rw[table_multiples (fun _ n=>n) cnts vals freq d u maxv hn hl hd hu hlo hhi hv
      (fun i hi=>(he i hi).1) (fun v hv hn=>(hz v hv hn).1),length_sum,pool_expand_sum vals freq d _ hf]
    simp only[Int.one_mul]
  constructor
  · rw[table_multiples (fun v n=>(v*n)%998244353) sums vals freq d u maxv hn hl hd hu hlo hhi hv
      (fun i hi=>(he i hi).2.1) (fun v hv hn=>(hz v hv hn).2.1)]
    have hid : (divisible_pool (expand vals freq) d).sum=
        ((divisible_pool (expand vals freq) d).map (fun x=>x)).sum := by rw[List.map_id']
    rw[hid,pool_expand_sum vals freq d _ hf]
    apply map_mod_congr
    intro q
    split <;> simp only[Int.emod_emod]
  · rw[table_multiples (fun v n=>(v*v*n)%998244353) squares vals freq d u maxv hn hl hd hu hlo hhi hv
      (fun i hi=>(he i hi).2.2) (fun v hv hn=>(hz v hv hn).2.2),pool_expand_sum vals freq d _ hf]
    apply map_mod_congr
    intro q
    split <;> simp only[Int.emod_emod]

theorem pool_closed (vals freq cnts sums squares : List Int) (d u maxv k S S2 : Int)
    (hn : vals.Nodup) (hl : Zlength freq=Zlength vals)
    (ha : aggregate_arrays vals freq cnts sums squares maxv)
    (hd : 1 ≤ d) (hu : 0 ≤ u) (hlo : u*d ≤ maxv) (hhi : maxv < (u+1)*d)
    (hv : ∀ i,0 ≤ i ∧ i < Zlength vals → 1 ≤ Znth i vals 0 ∧ Znth i vals 0 ≤ maxv)
    (hf : ∀ n ∈ freq,0 ≤ n) (hp : PoolAggregate cnts sums squares d u k S S2) :
    pool_closed_form k S S2=pool_weight vals freq d%998244353 := by
  have hh:=pool_aggregate vals freq cnts sums squares d u maxv hn hl ha hd hu hlo hhi hv hf
  obtain ⟨hk,hs,hs2⟩:=hp
  rw[pool_weight,weight_closed,hk,hh.1,hs,hh.2.1,hs2,hh.2.2]
  congr 2
  congr 2
  funext x
  ring

def modulus : Int := 998244353
abbrev F := ZMod 998244353

theorem cast_mod (x : Int) : ((x%998244353:Int):F)=(x:F) := ZMod.intCast_mod x 998244353

theorem cast_pow (x e : Int) (he : 0 ≤ e) : ((Z.pow x e:Int):F)=(x:F)^e.toNat := by
  rw[pow_as_nat x e he,Int.cast_pow]

theorem cast_mod_eq (x y : Int) : (x:F)=(y:F) ↔ x%998244353=y%998244353 :=
  ZMod.intCast_eq_intCast_iff' x y 998244353

theorem rem_eq_mod (a : Int) (ha : 0 ≤ a) : Z.rem a 998244353=a%998244353 := Int.tmod_eq_emod_of_nonneg ha

theorem mod_bounds (a : Int) : 0 ≤ a%998244353 ∧ a%998244353 < 998244353 :=
  ⟨Int.emod_nonneg a (by omega),Int.emod_lt_of_pos a (by omega)⟩

theorem rem_bounds (a : Int) (ha : 0 ≤ a) : 0 ≤ Z.rem a 998244353 ∧ Z.rem a 998244353 < 998244353 := by
  rw[rem_eq_mod a ha];exact mod_bounds a

theorem shift_one (x : Int) : Z.shiftr x 1=x/2 := by
  change x >>> 1=x/2;rw[Int.shiftRight_eq_div_pow];rfl

theorem land_one (x : Int) : Z.land x 1=x%2 := by
  have h:=Z.land_ones x 1 (by omega)
  change Z.land x 1=Int.fmod x 2 at h
  rw[Int.fmod_eq_emod_of_nonneg x (by omega)] at h;exact h

theorem shift_bounds (x : Int) (hx : 0 ≤ x) : 0 ≤ Z.shiftr x 1 ∧ Z.shiftr x 1 ≤ x := by rw[shift_one];omega

theorem shift_odd (x : Int) (h : Z.land x 1 ≠ 0) : x=2*Z.shiftr x 1+1 := by rw[land_one] at h;rw[shift_one];omega

theorem shift_even (x : Int) (h : Z.land x 1=0) : x=2*Z.shiftr x 1 := by rw[land_one] at h;rw[shift_one];omega

theorem pow_even (base q : Int) (hq : 0 ≤ q) : Z.pow base (2*q)=Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q).toNat=2*q.toNat by omega,pow_mul,pow_two]

theorem pow_odd (base q : Int) (hq : 0 ≤ q) : Z.pow base (2*q+1)=base*Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q+1) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q+1).toNat=2*q.toNat+1 by omega,pow_succ,pow_mul,pow_two,mul_comm]

theorem pow_initial (b e : Int) (hb : 0 ≤ b ∧ b < 998244353) : PowmodState b e (Z.rem b 998244353) e 1 := by
  rw[rem_eq_mod b hb.1,Int.emod_eq_of_lt hb.1 hb.2]
  unfold PowmodState pow_mod
  rw[Int.one_mul,Int.emod_emod]

theorem pow_step (b0 e0 b e r : Int) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : PowmodState b0 e0 b e r) :
    PowmodState b0 e0 (Z.rem (b*b) 998244353) (Z.shiftr e 1)
      (if Z.land e 1=0 then r else Z.rem (r*b) 998244353) := by
  have hq:=(shift_bounds e he).1
  unfold PowmodState pow_mod at hs ⊢
  rw[hs]
  apply (cast_mod_eq _ _).mp
  rw[Int.cast_mul,Int.cast_mul,cast_mod,cast_mod]
  rw[rem_eq_mod (b*b) (mul_self_nonneg b)]
  by_cases hp : Z.land e 1=0
  · have heq : Z.pow b e=Z.pow (b*b) (Z.shiftr e 1) := (congrArg (Z.pow b) (shift_even e hp)).trans (pow_even b _ hq)
    rw[if_pos hp,heq,cast_pow _ _ hq,cast_pow _ _ hq,cast_mod]
  · have heq : Z.pow b e=b*Z.pow (b*b) (Z.shiftr e 1) := (congrArg (Z.pow b) (shift_odd e hp)).trans (pow_odd b _ hq)
    rw[if_neg hp,rem_eq_mod (r*b) (mul_nonneg hr hb),heq]
    simp only[Int.cast_mul,cast_pow _ _ hq,cast_mod]
    ring

theorem pow_final (b0 e0 b e r : Int) (hs : PowmodState b0 e0 b e r)
    (he : e=0) (hr : 0 ≤ r ∧ r < 998244353) : r=pow_mod b0 e0 := by
  unfold PowmodState at hs
  subst e
  change pow_mod b0 e0=(r*1)%998244353 at hs
  rw[Int.mul_one,Int.emod_eq_of_lt hr.1 hr.2] at hs
  exact hs.symm

theorem prefix_step (L : List Int) (d t : Int) (ht : 1 ≤ t) :
    multiple_prefix_sum L d t=multiple_prefix_sum L d (t-1)+Znth (t*d) L 0 := by
  unfold multiple_prefix_sum
  rw[Int.sub_add_cancel,sum_Z_range_extend_right 1 t _ ht]

theorem aggregate_initial (cnts sums squares : List Int) (d : Int) : PoolAggregate cnts sums squares d 0 0 0 0 := by
  exact ⟨rfl,rfl,rfl⟩

theorem aggregate_step (cnts sums squares : List Int) (d t k S S2 : Int) (ht : 1 ≤ t)
    (hp : PoolAggregate cnts sums squares d (t-1) k S S2)
    (hs : 0 ≤ S+Znth (t*d) sums 0) (hs2 : 0 ≤ S2+Znth (t*d) squares 0) :
    PoolAggregate cnts sums squares d t (k+Znth (t*d) cnts 0)
      (Z.rem (S+Znth (t*d) sums 0) 998244353) (Z.rem (S2+Znth (t*d) squares 0) 998244353) := by
  obtain ⟨hk,hS,hS2⟩:=hp
  unfold PoolAggregate
  rw[prefix_step cnts d t ht,prefix_step sums d t ht,prefix_step squares d t ht,
    rem_eq_mod _ hs,rem_eq_mod _ hs2,hk,hS,hS2,Int.emod_add_emod,Int.emod_add_emod]
  exact ⟨rfl,rfl,rfl⟩

theorem peel_initial (vals freq : List Int) (d cur : Int) (hc : cur=pool_weight vals freq d%998244353) :
    PeelState vals freq d 1 cur := by
  unfold PeelState
  rw[sum_Z_range_empty 2 (1+1) _ (by omega),Int.sub_zero]
  exact hc

theorem peel_step (vals freq anslist : List Int) (d t maxv cur : Int)
    (hd : 1 ≤ d) (ht : 2 ≤ t) (hv : t*d ≤ maxv)
    (hp : PeelState vals freq d (t-1) cur) (ha : AnsExactPrefix vals freq maxv anslist d)
    (hc : 0 ≤ cur ∧ cur < 998244353) (hb : 0 ≤ Znth (t*d) anslist 0 ∧ Znth (t*d) anslist 0 < 998244353) :
    PeelState vals freq d t (Z.rem (cur-Z.rem (Znth (t*d) anslist 0) 998244353+998244353) 998244353) := by
  have he:=ha (t*d) ⟨by nlinarith only[ht,hd],hv⟩
  rw[rem_eq_mod _ hb.1,Int.emod_eq_of_lt hb.1 hb.2]
  rw[rem_eq_mod _ (by omega)]
  unfold PeelState at hp ⊢
  rw[Int.sub_add_cancel] at hp
  rw[sum_Z_range_extend_right 2 t _ ht,hp,he]
  apply (cast_mod_eq _ _).mp
  simp only[Int.cast_add,Int.cast_sub,cast_mod]
  have hz : ((998244353:Int):F)=0 := by simpa only[Int.emod_self,Int.cast_zero] using (cast_mod 998244353).symm
  rw[hz]
  ring

theorem peel_finish (vals freq : List Int) (d t maxv cur : Int)
    (hd : 1 ≤ d) (ht : 2 ≤ t) (hlo : (t-1)*d ≤ maxv) (hhi : maxv < t*d)
    (hv : ∀ x ∈ vals,1 ≤ x ∧ x ≤ maxv) (hp : PeelState vals freq d (t-1) cur) :
    cur=exact_gcd_weight vals freq d%998244353 := by
  unfold PeelState at hp
  rw[pool_partition vals freq d (t-1) maxv hd (by omega) hlo (by nlinarith only[hhi]) hv,
    sum_Z_range_cons 1 (t-1+1) _ (by omega)] at hp
  rw[Int.one_mul] at hp
  change cur=((exact_gcd_weight vals freq d+SumLib.sum (fun i : Int=>2 ≤ i ∧ i < t-1+1) (fun i=>exact_gcd_weight vals freq (i*d)))-SumLib.sum (fun i : Int=>2 ≤ i ∧ i < t-1+1) (fun i=>exact_gcd_weight vals freq (i*d)))%998244353 at hp
  rw[Int.add_sub_cancel] at hp
  exact hp

theorem answer_step (vals freq anslist : List Int) (d maxv cur : Int)
    (hl : Zlength anslist=maxv+1) (hd : 0 ≤ d ∧ d < Zlength anslist) (ha : AnsExactPrefix vals freq maxv anslist d)
    (hc : cur=exact_gcd_weight vals freq d%998244353) :
    AnsExactPrefix vals freq maxv (replace_Znth d cur anslist) (d-1) := by
  intro w hw
  by_cases he : w=d
  · subst w;rw[Znth_replace_Znth_Same 0 anslist d cur hd];exact hc
  · rw[Znth_replace_Znth_Diff 0 anslist d w cur hd ⟨by omega,by omega⟩ (Ne.symm he)];exact ha w ⟨by omega,hw.2⟩

theorem maximum_lower (vals : List Int) : 1 ≤ maximum_value vals := by
  induction vals with
  | nil => exact le_refl _
  | cons x xs ih => exact le_trans ih (le_max_right x (maximum_value xs))

theorem maximum_mem (vals : List Int) (x : Int) (hx : x ∈ vals) : x ≤ maximum_value vals := by
  induction vals with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|ht
    · subst x;exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

theorem maximum_upper (vals : List Int) (h : ∀ x ∈ vals,x ≤ 100000) : maximum_value vals ≤ 100000 := by
  induction vals with
  | nil => change (1:Int) ≤ 100000;omega
  | cons x xs ih =>
    exact max_le (h x (List.mem_cons.mpr (Or.inl rfl))) (ih (fun y hy=>h y (List.mem_cons.mpr (Or.inr hy))))

theorem values_bounds (vals : List Int) (h : ∀ i,0 ≤ i ∧ i < Zlength vals → 1 ≤ Znth i vals 0 ∧ Znth i vals 0 ≤ 100000) :
    ∀ x ∈ vals,1 ≤ x ∧ x ≤ maximum_value vals := by
  intro x hx
  obtain ⟨i,hi,he⟩:=mem_index vals x hx
  exact ⟨he ▸ (h i hi).1,maximum_mem vals x hx⟩

theorem rem_signed (a : Int) : -998244353 < Z.rem a 998244353 ∧ Z.rem a 998244353 < 998244353 :=
  ⟨Int.lt_tmod_of_pos a (by omega),Int.tmod_lt_of_pos a (by omega)⟩

theorem cast_rem (a : Int) : ((Z.rem a 998244353:Int):F)=(a:F) := by
  have h:=congrArg (fun z : Int=>(z:F)) (Int.tmod_add_mul_tdiv a 998244353)
  have hz : ((998244353:Int):F)=0 := by simpa only[Int.emod_self,Int.cast_zero] using (cast_mod 998244353).symm
  simp only[Int.cast_add,Int.cast_mul,hz,zero_mul,add_zero] at h
  exact h

theorem table_bounds (vals freq cnts sums squares : List Int) (maxv : Int)
    (ha : aggregate_arrays vals freq cnts sums squares maxv) (hl : Zlength freq=Zlength vals)
    (hf : ∀ i,0 ≤ i ∧ i < Zlength freq → 1 ≤ Znth i freq 0 ∧ Znth i freq 0 ≤ 1000000000) :
    ∀ w,0 ≤ w ∧ w ≤ maxv →
      (((((0 ≤ Znth w cnts 0 ∧ Znth w cnts 0 ≤ 1000000000) ∧ 0 ≤ Znth w sums 0) ∧ Znth w sums 0 < 998244353)
        ∧ 0 ≤ Znth w squares 0) ∧ Znth w squares 0 < 998244353) := by
  intro w hw
  by_cases hm : w ∈ vals
  · obtain ⟨i,hi,he⟩:=mem_index vals w hm
    have hh:=ha.2.2.2.1 i hi
    have hb:=hf i (by rw[hl];exact hi)
    rw[he] at hh
    have hs:=mod_bounds (w*Znth i freq 0)
    have hq:=mod_bounds (w*w*Znth i freq 0)
    rw[hh.1,hh.2.1,hh.2.2]
    exact ⟨⟨⟨⟨⟨by omega,hb.2⟩,hs.1⟩,hs.2⟩,hq.1⟩,hq.2⟩
  · obtain ⟨hc,hs,hq⟩:=ha.2.2.2.2 w hw hm
    rw[hc,hs,hq]
    omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib
