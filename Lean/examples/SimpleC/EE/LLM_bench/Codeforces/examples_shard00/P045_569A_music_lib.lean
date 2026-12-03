import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib
open AUXLib

def DownloadedAt (s q time : Int) : Int := s + Z.div (time*(q-1)) q
def CanFinishFrom (t s q start : Int) : Prop := DownloadedAt s q (start+t)≥t
def PlaybackStarts (t s q : Int) (starts : List Int) : Prop :=
  0<Zlength starts ∧ Znth 0 starts 0=0 ∧
  (∀ i, 0≤i ∧ i<Zlength starts-1 →
    Znth (i+1) starts 0-Znth i starts 0=DownloadedAt s q (Znth (i+1) starts 0) ∧
    ¬CanFinishFrom t s q (Znth i starts 0)) ∧
  CanFinishFrom t s q (Znth (Zlength starts-1) starts 0)
def Pre (t s q : Int) : Prop := (2≤q ∧ q≤10000) ∧ (1≤s ∧ s<t) ∧ t≤100000
def Spec (t s q out : Int) : Prop := ∃ starts, PlaybackStarts t s q starts ∧ out=Zlength starts
def MusicLoopInvariant (t initial q count current : Int) : Prop :=
  0≤count ∧ current=initial*Z.pow q count ∧ ∀ i, 0≤i ∧ i<count → initial*Z.pow q i<t

theorem pow_succ_nonneg (q i : Int) (hi : 0≤i) : Z.pow q (i+1)=q*Z.pow q i := by
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  change q^(n+1)=q*q^n
  rw [pow_succ,Int.mul_comm]

theorem geometric_quotient_exact (q i : Int) (hq : 1<q) (hi : 0≤i) :
    (q-1)*((Z.pow q i-1)/(q-1))=Z.pow q i-1 := by
  have hd : ∃ k, Z.pow q i-1=k*(q-1) := by
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    clear hi
    induction n with
    | zero => exact ⟨0,by simp only [Z.pow,pow_zero,Int.sub_self,Int.zero_mul]⟩
    | succ n ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨q*k+1,?_⟩
      change q^(n+1)-1=(q*k+1)*(q-1)
      change q^n-1=k*(q-1) at hk
      rw [pow_succ]
      nlinarith
  obtain ⟨k,hk⟩ := hd
  rw [hk,Int.mul_ediv_cancel _ (by omega)]
  exact Int.mul_comm _ _

theorem geometric_quotient_step (q i : Int) (hq : 1<q) (hi : 0≤i) :
    (Z.pow q (i+1)-1)/(q-1)=q*((Z.pow q i-1)/(q-1))+1 := by
  have h0 := geometric_quotient_exact q i hq hi
  have h1 := geometric_quotient_exact q (i+1) hq (by omega)
  rw [pow_succ_nonneg q i hi] at h1
  rw [pow_succ_nonneg q i hi]
  nlinarith


theorem range_length (low : Int) (n : Nat) : Zlength (SumLib.Zrange_aux low n)=n := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih =>
    simp only [SumLib.Zrange_aux,Zlength_cons,ih,Int.natCast_add,Int.natCast_one]

theorem range_nth (n : Nat) (low i : Int) (hi : 0≤i ∧ i<n) :
    Znth i (SumLib.Zrange_aux low n) 0=low+i := by
  induction n generalizing low i with
  | zero => omega
  | succ n ih =>
    rw [SumLib.Zrange_aux]
    by_cases hz : i=0
    · subst i; rw [Znth0_cons,Int.add_zero]
    · rw [Znth_cons 0 i low (SumLib.Zrange_aux (low+1) n) (by omega),ih (low+1) (i-1) (by omega)]
      omega

theorem downloaded_at_start_plus (t initial q i : Int) (hq : 1<q) (hi : 0≤i) :
    DownloadedAt initial q (initial*q*((Z.pow q i-1)/(q-1))+t)=
      initial*Z.pow q i+(t*(q-1))/q := by
  unfold DownloadedAt Z.div
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by omega)]
  have hg := geometric_quotient_exact q i hq hi
  have he : (initial*q*((Z.pow q i-1)/(q-1))+t)*(q-1)=
      (initial*(Z.pow q i-1))*q+t*(q-1) := by
    calc
      _ = (initial*((q-1)*((Z.pow q i-1)/(q-1))))*q+t*(q-1) := by ring
      _ = _ := by rw [hg]
  rw [he,Int.mul_add_ediv_right _ _ (by omega)]
  ring

theorem can_finish_iff (t initial q i : Int) (hq : 1<q) (hi : 0≤i) :
    CanFinishFrom t initial q (initial*q*((Z.pow q i-1)/(q-1))) ↔ initial*Z.pow q (i+1)≥t := by
  unfold CanFinishFrom
  rw [downloaded_at_start_plus t initial q i hq hi,pow_succ_nonneg q i hi]
  have hd := Int.mul_ediv_add_emod (t*(q-1)) q
  have hm0 := Int.emod_nonneg (t*(q-1)) (by omega : q≠0)
  have hmq := Int.emod_lt_of_pos (t*(q-1)) (by omega : 0<q)
  constructor <;> intro h <;> nlinarith

theorem restart_gap (initial q i : Int) (hq : 1<q) (hi : 0≤i) :
    initial*q*((Z.pow q (i+1)-1)/(q-1))-initial*q*((Z.pow q i-1)/(q-1))=
      DownloadedAt initial q (initial*q*((Z.pow q (i+1)-1)/(q-1))) := by
  have hd := downloaded_at_start_plus 0 initial q (i+1) hq (by omega)
  simp only [Int.add_zero,Int.zero_mul,Int.zero_ediv] at hd
  rw [hd,geometric_quotient_step q i hq hi,pow_succ_nonneg q i hi]
  have hg := geometric_quotient_exact q i hq hi
  calc
    _ = initial*q*((q-1)*((Z.pow q i-1)/(q-1))+1) := by ring
    _ = _ := by rw [hg]; ring


theorem music_loop_invariant_implies_spec__final_result (t initial q count current : Int)
    (hq : 2≤q) (hinit : 1≤initial ∧ initial<t) (hexit : current≥t)
    (hinv : MusicLoopInvariant t initial q count current) : Spec t initial q count := by
  obtain ⟨hc,hcurrent,hprior⟩ := hinv
  have hcp : 0<count := by
    by_contra h
    have hz : count=0 := by omega
    rw [hz] at hcurrent
    change current=initial*1 at hcurrent
    omega
  let f := fun i : Int => initial*q*((Z.pow q i-1)/(q-1))
  let starts := (SumLib.Zrange 0 count).map f
  have hlen : Zlength (SumLib.Zrange 0 count)=count := by
    unfold SumLib.Zrange
    rw [range_length]
    omega
  have hstarts : Zlength starts=count := by
    change Zlength ((SumLib.Zrange 0 count).map f)=count
    exact (ListLib.Zlength_map f (SumLib.Zrange 0 count)).trans hlen
  have hindex : ∀ i, 0≤i ∧ i<count → Znth i starts 0=f i := by
    intro i hi
    have hm : Znth i ((SumLib.Zrange 0 count).map f) 0=f (Znth i (SumLib.Zrange 0 count) 0) :=
      ListLib.Znth_map f (SumLib.Zrange 0 count) i 0 0 (by change 0≤i ∧ i<Zlength (SumLib.Zrange 0 count);omega)
    change Znth i ((SumLib.Zrange 0 count).map f) 0=f i
    rw [hm]
    have hr : Znth i (SumLib.Zrange 0 count) 0=i := by
      unfold SumLib.Zrange
      rw [range_nth _ 0 i (by omega),Int.zero_add]
    rw [hr]
  refine ⟨starts,?_,hstarts.symm⟩
  unfold PlaybackStarts
  rw [hstarts]
  refine ⟨hcp,?_,?_,?_⟩
  · rw [hindex 0 (by omega)]
    simp only [f,Z.pow,pow_zero,Int.sub_self,Int.zero_ediv,Int.mul_zero]
  · intro i hi
    rw [hindex i (by omega),hindex (i+1) (by omega)]
    constructor
    · exact restart_gap initial q i (by omega) (by omega)
    · intro hfinish
      have hcan := (can_finish_iff t initial q i (by omega) (by omega)).mp hfinish
      have hbefore := hprior (i+1) (by omega)
      omega
  · rw [hindex (count-1) (by omega)]
    apply (can_finish_iff t initial q (count-1) (by omega) (by omega)).mpr
    rw [show count-1+1=count by omega,←hcurrent]
    exact hexit

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P045_569A_music_lib
