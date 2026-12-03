import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib
import Mathlib.Data.Nat.Prime.Int
namespace CF09P082
open AUXLib
noncomputable section

theorem prime_ge_two {p:Int} (hp:Prime p) : 2≤p := by
  have h:=hp.two_le
  omega

theorem prime_mul {p a b:Int} (hp:Prime p) (hd:p∣a*b) : p∣a ∨ p∣b := by
  have hpos:=prime_ge_two hp
  have hpr:_root_.Prime p:=by simpa only [Int.toNat_of_nonneg (by omega : 0≤p)] using Nat.prime_iff_prime_int.mp hp
  exact hpr.dvd_or_dvd hd

theorem positive_dvd_le {a b:Int} (ha:0<a) (hb:0<b) (hd:a∣b) : a≤b := by
  obtain ⟨k,hk⟩:=hd
  have hk1:1≤k:=by nlinarith
  nlinarith

theorem prime_dvd_prime {p q:Int} (hp:Prime p) (hq:Prime q) (hd:p∣q) : p=q := by
  have hp2:=prime_ge_two hp
  have hq2:=prime_ge_two hq
  have hn:p.toNat∣q.toNat:=by
    apply Int.natCast_dvd_natCast.mp
    simpa only [Int.toNat_of_nonneg (by omega : 0≤p),Int.toNat_of_nonneg (by omega : 0≤q)] using hd
  have he:=(Nat.prime_dvd_prime_iff_eq hp hq).mp hn
  omega

theorem rem_dvd {v d:Int} (hv:0≤v) (hd:0<d) : Z.rem v d=0 ↔ d∣v := by
  change Int.tmod v d=0 ↔ d∣v
  rw [Int.tmod_eq_emod_of_nonneg hv]
  exact Int.dvd_iff_emod_eq_zero.symm

theorem factors_append {v0 v d:Int} {fs:List Int} (hf:FactorsSoFar v0 v fs) (hd:2≤d) (hdv:d∣v) :
    FactorsSoFar v0 v (fs++[d]) := by
  refine ⟨hf.1,hf.2.1,?_,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Forall.iff_forall_mem.mp hf.2.2.1 q hq
    · have he:q=d:=by simpa only [List.mem_singleton] using hq
      subst q
      exact ⟨hd,hdv.trans hf.2.1⟩
  · intro q hq hqv
    rcases hf.2.2.2 q hq hqv with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_append_left _ h)

theorem scan_step {v0 v d:Int} {fs:List Int} (h:AddFactorsScan v0 v d fs) (hd:2≤d) (hr:Z.rem v d≠0) :
    AddFactorsScan v0 v (d+1) fs := by
  refine ⟨h.1,?_,h.2.2⟩
  intro q hq hqd hdiv
  by_cases he:q=d
  · subst q
    have hv:=h.1.1
    exact hr ((rem_dvd (by omega : 0≤v) (by omega : 0<d)).mpr hdiv)
  · exact h.2.1 q hq (by omega) hdiv

theorem scan_init {v:Int} (hv:1≤v) : AddFactorsScan v v 2 [] := by
  refine ⟨⟨hv,dvd_refl _,Forall.nil,?_⟩,?_,?_⟩
  · intro q hq hd; exact Or.inl hd
  · intro q hq hlt; omega
  · change 1*v≤v; omega

theorem scan_extract {v0 v d:Int} {fs:List Int} (h:AddFactorsScan v0 v d fs) (hd:2≤d) (hdv:d∣v) :
    AddFactorsExtract v0 v d (fs++[d]) := by
  refine ⟨factors_append h.1 hd hdv,h.2.1,hd,List.mem_append_right _ (List.mem_cons_self),?_⟩
  rw [Zlength_app,Zlength_cons,Zlength_nil]
  simpa only [add_sub_cancel_right,zero_add] using h.2.2

theorem factors_divide {v0 v d w:Int} {fs:List Int} (h:FactorsSoFar v0 v fs) (hd:2≤d) (hw:1≤w)
    (he:v=d*w) (hin:d∈fs) (scan:∀q:Int,2≤q → q<d → ¬q∣v) : FactorsSoFar v0 w fs := by
  have hdv:d∣v:=⟨w,he⟩
  have hwv:w∣v:=⟨d,by rw [he]; ring⟩
  refine ⟨hw,hwv.trans h.2.1,h.2.2.1,?_⟩
  intro q hq hqv0
  rcases h.2.2.2 q hq hqv0 with hqv | hqin
  · rw [he] at hqv
    rcases prime_mul hq hqv with hqd | hqw
    · have hq2:=prime_ge_two hq
      have hle:=positive_dvd_le (by omega : 0<q) (by omega : 0<d) hqd
      have heq:q=d:=by
        by_contra hne
        exact scan q hq2 (by omega) (hqd.trans hdv)
      exact Or.inr (heq ▸ hin)
    · exact Or.inl hqw
  · exact Or.inr hqin

theorem residual_append {v0 v:Int} {fs:List Int} (h:AddFactorsResidual v0 v fs) (hv:1<v) (hlen:Zlength fs≤29) :
    AddFactorsResult v0 (fs++[v]) := by
  have hp:Prime v:=h.2.1.resolve_left (by omega)
  refine ⟨?_,?_,?_⟩
  · apply Forall.iff_forall_mem.mpr
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact Forall.iff_forall_mem.mp h.1.2.2.1 q hq
    · have he:q=v:=by simpa only [List.mem_singleton] using hq
      subst q; exact ⟨by omega,h.1.2.1⟩
  · intro q hq hd
    rcases h.1.2.2.2 q hq hd with hdiv | hmem
    · have he:=prime_dvd_prime hq hp hdiv
      rw [he]
      exact List.mem_append_right _ (List.mem_cons_self)
    · exact List.mem_append_left _ hmem
  · rw [Zlength_app,Zlength_cons,Zlength_nil]; omega

theorem residual_one {v0 v:Int} {fs:List Int} (h:AddFactorsResidual v0 v fs) (hv:v≤1) (hlen:Zlength fs≤29) :
    AddFactorsResult v0 fs := by
  have he:v=1:=by have hh:=h.1.1; omega
  refine ⟨h.1.2.2.1,?_,by omega⟩
  intro q hq hd
  rcases h.1.2.2.2 q hq hd with hdiv | hmem
  · rw [he] at hdiv
    have hq2:=prime_ge_two hq
    have hle:=positive_dvd_le (by omega : 0<q) (by decide : (0:Int)<1) hdiv
    omega
  · exact hmem
end
end CF09P082
