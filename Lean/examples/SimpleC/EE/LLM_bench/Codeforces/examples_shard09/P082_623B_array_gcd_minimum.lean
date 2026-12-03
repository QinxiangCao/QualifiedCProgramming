import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_lib
namespace CF09P082
open AUXLib MaxMinLib
noncomputable section

theorem dp_normal {S:Int→Prop} {v:Int} : DPValue S v ↔
    (S v ∧ (∀c:Int,S c → v≤c) ∧ v≤INF) ∨ (v=INF ∧ ∀c:Int,S c → INF≤c) := by
  constructor
  · rintro (⟨⟨w,⟨hw,hu⟩,he⟩,hle⟩ | ⟨hu,he⟩)
    · change w=v at he
      subst w
      exact Or.inl ⟨hw,hu,hle⟩
    · exact Or.inr ⟨he,hu⟩
  · rintro (⟨hv,hu,hle⟩ | ⟨he,hu⟩)
    · exact Or.inl ⟨⟨v,⟨hv,hu⟩,rfl⟩,hle⟩
    · exact Or.inr ⟨hu,he⟩

theorem dp_upper {S:Int→Prop} {v:Int} (h:DPValue S v) : v≤INF := by
  rcases dp_normal.mp h with h | h
  · exact h.2.2
  · omega

theorem dp_lower {S:Int→Prop} {v c:Int} (h:DPValue S v) (hc:S c) : v≤c := by
  rcases dp_normal.mp h with h | h
  · exact h.2.1 c hc
  · rw [h.1]; exact h.2 c hc

theorem dp_finite {S:Int→Prop} {v:Int} (h:DPValue S v) (hv:v<INF) : S v := by
  rcases dp_normal.mp h with h | h
  · exact h.1
  · omega

theorem dp_empty {S:Int→Prop} (h:∀c:Int,¬S c) : DPValue S INF := by
  apply dp_normal.mpr
  exact Or.inr ⟨rfl,fun c hc => False.elim (h c hc)⟩

theorem dp_congr {S T:Int→Prop} {v:Int} (he:∀c,S c↔T c) (h:DPValue S v) : DPValue T v := by
  apply dp_normal.mpr
  rcases dp_normal.mp h with h | h
  · exact Or.inl ⟨(he v).mp h.1,fun c hc => h.2.1 c ((he c).mpr hc),h.2.2⟩
  · exact Or.inr ⟨h.1,fun c hc => h.2 c ((he c).mpr hc)⟩

theorem dp_singleton (v:Int) (hv:v≤INF) : DPValue (fun c => c=v) v := by
  apply dp_normal.mpr
  exact Or.inl ⟨rfl,fun c hc => by omega,hv⟩

theorem dp_union {S T:Int→Prop} {a b:Int} (ha:DPValue S a) (hb:DPValue T b) :
    DPValue (fun c => S c ∨ T c) (min a b) := by
  apply dp_normal.mpr
  by_cases hab:a≤b
  · rw [min_eq_left hab]
    rcases dp_normal.mp ha with ha' | ha'
    · exact Or.inl ⟨Or.inl ha'.1,fun c hc => hc.elim (ha'.2.1 c) (fun ht => le_trans hab (dp_lower hb ht)),ha'.2.2⟩
    · right
      refine ⟨ha'.1,?_⟩
      intro c hc
      rcases hc with hc | hc
      · exact ha'.2 c hc
      · have hh:=dp_lower hb hc; omega
  · rw [min_eq_right (by omega)]
    rcases dp_normal.mp hb with hb' | hb'
    · exact Or.inl ⟨Or.inr hb'.1,fun c hc => hc.elim (fun hs => le_trans (by omega) (dp_lower ha hs)) (hb'.2.1 c),hb'.2.2⟩
    · right
      refine ⟨hb'.1,?_⟩
      intro c hc
      rcases hc with hc | hc
      · have hh:=dp_lower ha hc; omega
      · exact hb'.2 c hc

theorem dp_nonnegative {S:Int→Prop} {v:Int} (h:DPValue S v) (hs:∀c,S c→0≤c) : 0≤v := by
  rcases dp_normal.mp h with h | h
  · exact hs v h.1
  · rw [h.1]; decide

theorem dp_add {S:Int→Prop} {v delta:Int} (hd:0≤delta) (h:DPValue S v) :
    DPValue (fun c => ∃old:Int,S old ∧ c=old+delta) (min INF (v+delta)) := by
  apply dp_normal.mpr
  by_cases hlarge:INF≤v+delta
  · rw [min_eq_left hlarge]
    right
    refine ⟨rfl,?_⟩
    rintro c ⟨old,ho,he⟩
    have hh:=dp_lower h ho
    omega
  · rw [min_eq_right (by omega)]
    have hv:v<INF:=by omega
    left
    refine ⟨⟨v,dp_finite h hv,rfl⟩,?_,by omega⟩
    rintro c ⟨old,ho,he⟩
    have hh:=dp_lower h ho
    omega
end
end CF09P082
