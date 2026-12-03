import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P041_1054C_candies_distribution_lib
open AUXLib
open SumLib (Zrange Zrange_aux)

def upper (a : List Int) (i lo hi : Int) : Int := Zlength ((Zrange lo hi).filter (fun j=>decide (Znth i a 0<Znth j a 0)))
def ExplainsCandyReports (l r a : List Int) : Prop :=
  Zlength a=Zlength l ∧ Forall (fun x=>1≤x ∧ x≤Zlength a) a ∧
  ∀ i,0≤i ∧ i<Zlength a → Znth i l 0=upper a i 0 i ∧ Znth i r 0=upper a i (i+1) (Zlength a)
def Pre (l r : List Int) : Prop :=
  (1≤Zlength l ∧ Zlength l≤1000) ∧ Zlength r=Zlength l ∧
  Forall (fun x=>0≤x ∧ x≤Zlength l) l ∧ Forall (fun x=>0≤x ∧ x≤Zlength l) r
def Spec (l r : List Int) (out : Option (List Int)) : Prop :=
  (∃ a,out=some a ∧ ExplainsCandyReports l r a) ∨ (out=none ∧ ∀ a,¬ExplainsCandyReports l r a)
def CandyCandidateAt (n : Int) (l r : List Int) (i : Int) : Int := n-Znth i l 0-Znth i r 0
def CandyCandidatePrefix (n : Int) (l r : List Int) (k : Int) (a : List Int) : Prop :=
  Zlength a=k ∧ ∀ i,0≤i ∧ i<k → Znth i a 0=CandyCandidateAt n l r i
def CandyLeftCount (a : List Int) (i j count : Int) : Prop := count=upper a i 0 j
def CandyRightCount (a : List Int) (i j count : Int) : Prop := count=upper a i (i+1) j
def CandyCheckedPrefix (l r a : List Int) (k : Int) : Prop :=
  ∀ i,0≤i ∧ i<k → (1≤Znth i a 0 ∧ Znth i a 0≤Zlength a) ∧
    Znth i l 0=upper a i 0 i ∧ Znth i r 0=upper a i (i+1) (Zlength a)

theorem candidate_zero (n : Int) (l r : List Int) : CandyCandidatePrefix n l r 0 [] := by
  exact ⟨rfl,fun i hi=>by omega⟩
theorem candidate_snoc (n : Int) (l r : List Int) (i : Int) (a : List Int)
    (h : CandyCandidatePrefix n l r i a) (hi : 0≤i ∧ i<n) :
    CandyCandidatePrefix n l r (i+1) (a++[CandyCandidateAt n l r i]) := by
  have hlen := h.1
  refine ⟨by rw [Zlength_app,h.1];change i+1=i+1;rfl,?_⟩
  intro j hj
  by_cases hji : j<i
  · have he : Znth j (a++[CandyCandidateAt n l r i]) 0=Znth j a 0 :=
      ListLib.app_Znth1 0 a [CandyCandidateAt n l r i] j (by change 0≤j ∧ j<Zlength a;omega)
    rw [he]
    exact h.2 j ⟨hj.1,hji⟩
  · have he : j=i := by omega
    subst j
    rw [app_Znth2 0 a [CandyCandidateAt n l r i] i (by omega),h.1,Int.sub_self]
    rfl

theorem range_length_aux (n : Nat) (lo : Int) : Zlength (Zrange_aux lo n)=n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => rw [Zrange_aux,Zlength_cons,ih];omega
theorem range_length (lo hi : Int) (h : lo≤hi) : Zlength (Zrange lo hi)=hi-lo := by
  unfold Zrange
  rw [range_length_aux]
  omega
theorem range_join (lo mid hi : Int) (hm : lo≤mid) (hh : mid≤hi) :
    Zrange lo hi=Zrange lo mid++Zrange mid hi := by
  unfold Zrange
  rw [show (hi-lo).toNat=(mid-lo).toNat+(hi-mid).toNat by omega,SumLib.Zrange_aux_app]
  rw [show lo+Int.ofNat (mid-lo).toNat=mid by simp only [Int.ofNat_eq_coe];omega]
theorem range_snoc (lo hi : Int) (h : lo≤hi) : Zrange lo (hi+1)=Zrange lo hi++[hi] := by
  rw [range_join lo hi (hi+1) h (by omega)]
  congr 1
  unfold Zrange
  rw [show hi+1-hi=1 by omega]
  rfl
theorem range_split (n i : Int) (hi : 0≤i ∧ i<n) :
    Zrange 0 n=Zrange 0 i++i::Zrange (i+1) n := by
  rw [range_join 0 (i+1) n (by omega) (by omega),range_snoc 0 i hi.1,List.append_assoc]
  rfl

theorem upper_step (a : List Int) (i lo j : Int) (hj : lo≤j) :
    upper a i lo (j+1)=upper a i lo j+(if Znth i a 0<Znth j a 0 then 1 else 0) := by
  unfold upper
  rw [range_snoc lo j hj,List.filter_append,Zlength_app]
  by_cases h : Znth i a 0<Znth j a 0
  · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.filter_nil];rfl
  · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.filter_nil];rfl
theorem upper_empty (a : List Int) (i lo : Int) : upper a i lo lo=0 := by
  unfold upper Zrange
  rw [Int.sub_self]
  rfl
theorem left_zero (a : List Int) (i : Int) : CandyLeftCount a i 0 0 := (upper_empty a i 0).symm
theorem right_zero (a : List Int) (i : Int) : CandyRightCount a i (i+1) 0 := (upper_empty a i (i+1)).symm
theorem left_step (a : List Int) (i j count : Int) (hj : 0≤j) (h : CandyLeftCount a i j count) :
    CandyLeftCount a i (j+1) (count+(if Znth i a 0<Znth j a 0 then 1 else 0)) := by
  unfold CandyLeftCount at *
  rw [upper_step a i 0 j hj,←h]
theorem right_step (a : List Int) (i j count : Int) (hj : i+1≤j) (h : CandyRightCount a i j count) :
    CandyRightCount a i (j+1) (count+(if Znth i a 0<Znth j a 0 then 1 else 0)) := by
  unfold CandyRightCount at *
  rw [upper_step a i (i+1) j hj,←h]
theorem checked_step (l r a : List Int) (i cl cr : Int) (h : CandyCheckedPrefix l r a i)
    (hb : 1≤Znth i a 0 ∧ Znth i a 0≤Zlength a)
    (hl : CandyLeftCount a i i cl) (hr : CandyRightCount a i (Zlength a) cr)
    (el : cl=Znth i l 0) (er : cr=Znth i r 0) : CandyCheckedPrefix l r a (i+1) := by
  intro j hj
  by_cases he : j=i
  · subst j;exact ⟨hb,el.symm.trans hl,er.symm.trans hr⟩
  · exact h j (by omega)
theorem checked_complete (l r a : List Int) (hl : Zlength a=Zlength l)
    (h : CandyCheckedPrefix l r a (Zlength a)) : ExplainsCandyReports l r a := by
  exact ⟨hl,(Forall_Znth _ 0 a).mpr (fun i hi=>(h i hi).1),fun i hi=>(h i hi).2⟩

theorem filter_length_le (xs : List Int) (p q : Int→Bool) (h : ∀ x,x∈xs → p x=true → q x=true) :
    (xs.filter p).length≤(xs.filter q).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hi:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy))
    have hx:=h x (List.mem_cons_self)
    cases hp : p x <;> cases hq : q x <;>
      simp only [List.filter_cons,hp,hq,Bool.false_eq_true,↓reduceIte,List.length_cons] <;>
      first | omega | exact False.elim (Bool.noConfusion (hq.symm.trans (hx hp)))
theorem filter_length_lt (xs : List Int) (p q : Int→Bool) (h : ∀ x,x∈xs → p x=true → q x=true)
    (w : ∃ x,x∈xs ∧ p x=false ∧ q x=true) : (xs.filter p).length<(xs.filter q).length := by
  induction xs with
  | nil => rcases w with ⟨x,hx,_⟩;cases hx
  | cons x xs ih =>
    have ht : ∀ y,y∈xs → p y=true → q y=true := fun y hy=>h y (List.mem_cons_of_mem x hy)
    obtain ⟨y,hy,hp,hq⟩:=w
    rcases List.mem_cons.mp hy with he|hy
    · subst y
      have hl:=filter_length_le xs p q ht
      simp only [List.filter_cons,hp,hq,Bool.false_eq_true,↓reduceIte,List.length_cons]
      omega
    · have hl:=ih ht ⟨y,hy,hp,hq⟩
      have hx:=h x (List.mem_cons_self)
      cases he : p x <;> cases hf : q x <;>
        simp only [List.filter_cons,he,hf,Bool.false_eq_true,↓reduceIte,List.length_cons] <;>
        first | omega | exact False.elim (Bool.noConfusion (hf.symm.trans (hx he)))

theorem upper_strict (a : List Int) (n i j : Int) (hj : 0≤j ∧ j<n) (hv : Znth i a 0<Znth j a 0) :
    upper a j 0 n<upper a i 0 n := by
  apply Int.ofNat_lt.mpr
  apply filter_length_lt
  · intro k hk h
    simp only [decide_eq_true_eq] at h ⊢
    omega
  · refine ⟨j,(SumLib.In_Zrange 0 n j).mp hj,?_,?_⟩
    · exact decide_eq_false (by omega)
    · exact decide_eq_true hv
theorem upper_rank (a : List Int) (n i j : Int) (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n) :
    upper a j 0 n<upper a i 0 n ↔ Znth i a 0<Znth j a 0 := by
  constructor
  · intro h
    by_contra hn
    by_cases he : Znth i a 0=Znth j a 0
    · unfold upper at h;rw [he] at h;omega
    · have := upper_strict a n j i hi (by omega);omega
  · exact upper_strict a n i j hj
theorem reports_total (l r a : List Int) (i : Int) (h : ExplainsCandyReports l r a) (hi : 0≤i ∧ i<Zlength a) :
    Znth i l 0+Znth i r 0=upper a i 0 (Zlength a) := by
  obtain ⟨hl,hr⟩:=h.2.2 i hi
  unfold upper at *
  rw [range_split _ _ hi,List.filter_append,List.filter_cons]
  simp only [lt_self_iff_false,decide_false,Bool.false_eq_true,↓reduceIte,Zlength_app,←hl,←hr]
theorem upper_bound (a : List Int) (i : Int) (hi : 0≤i ∧ i<Zlength a) :
    0≤upper a i 0 (Zlength a) ∧ upper a i 0 (Zlength a)<Zlength a := by
  refine ⟨Zlength_nonneg _,?_⟩
  have h:=filter_length_lt (Zrange 0 (Zlength a)) (fun k=>decide (Znth i a 0<Znth k a 0)) (fun _=>true)
    (fun _ _ _=>rfl) ⟨i,(SumLib.In_Zrange _ _ _).mp hi,decide_eq_false (by omega),rfl⟩
  simp only [List.filter_true] at h
  have hr:=range_length 0 (Zlength a) (Zlength_nonneg a)
  change ((Zrange 0 (Zlength a)).length:Int)=Zlength a-0 at hr
  change (((Zrange 0 (Zlength a)).filter _).length:Int)<Zlength a
  omega
theorem candidate_rank (n : Int) (l r a candidate : List Int) (i j : Int)
    (hn : n=Zlength l) (ha : ExplainsCandyReports l r a) (hc : CandyCandidatePrefix n l r n candidate)
    (hi : 0≤i ∧ i<n) (hj : 0≤j ∧ j<n) :
    Znth i candidate 0<Znth j candidate 0 ↔ Znth i a 0<Znth j a 0 := by
  rw [hc.2 i hi,hc.2 j hj]
  unfold CandyCandidateAt
  have hai : 0≤i ∧ i<Zlength a := by have:=ha.1;omega
  have haj : 0≤j ∧ j<Zlength a := by have:=ha.1;omega
  have ht1:=reports_total l r a i ha hai
  have ht2:=reports_total l r a j ha haj
  have hk:=upper_rank a (Zlength a) i j hai haj
  omega
theorem candidate_canonical (n : Int) (l r a candidate : List Int)
    (hn : n=Zlength l) (ha : ExplainsCandyReports l r a) (hc : CandyCandidatePrefix n l r n candidate) :
    ExplainsCandyReports l r candidate := by
  refine ⟨hc.1.trans hn,(Forall_Znth _ 0 candidate).mpr ?_,?_⟩
  · intro i hi
    have hin : 0≤i ∧ i<n := by rw [hc.1] at hi;exact hi
    have hai : 0≤i ∧ i<Zlength a := by have:=ha.1;omega
    have ht:=reports_total l r a i ha hai
    have hb:=upper_bound a i hai
    rw [hc.2 i hin]
    unfold CandyCandidateAt
    rw [hc.1]
    have hal := ha.1
    omega
  · intro i hi
    have hin : 0≤i ∧ i<n := by rw [hc.1] at hi;exact hi
    have hai : 0≤i ∧ i<Zlength a := by have:=ha.1;omega
    have hlen : Zlength candidate=Zlength a := by have:=ha.1;have:=hc.1;omega
    have he (lo high : Int) (hlo : 0≤lo) (hhi : high≤n) : upper candidate i lo high=upper a i lo high := by
      unfold upper
      congr 1
      apply List.filter_congr
      intro k hk
      have hki := (SumLib.In_Zrange lo high k).mpr hk
      have hrel := candidate_rank n l r a candidate i k hn ha hc hin (by omega)
      by_cases hv : Znth i a 0<Znth k a 0
      · rw [decide_eq_true hv,decide_eq_true (hrel.mpr hv)]
      · rw [decide_eq_false hv,decide_eq_false (fun h=>hv (hrel.mp h))]
    obtain ⟨hl,hr⟩:=ha.2.2 i hai
    rw [he 0 i (by omega) (by omega),hlen,he (i+1) (Zlength a) (by omega) (by have:=ha.1;omega)]
    exact ⟨hl,hr⟩
theorem explains_bound (l r a : List Int) (i : Int) (h : ExplainsCandyReports l r a) (hi : 0≤i ∧ i<Zlength a) :
    1≤Znth i a 0 ∧ Znth i a 0≤Zlength a := (Forall_Znth _ 0 a).mp h.2.1 i hi

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P041_1054C_candies_distribution_lib
