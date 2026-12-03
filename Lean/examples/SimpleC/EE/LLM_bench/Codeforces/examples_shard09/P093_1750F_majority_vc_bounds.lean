import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_bounds
namespace CF09P093
open AUXLib
noncomputable section

theorem forall_nth_default {p:Int → Prop} {l:List Int} (h:Forall p l) (d:Int) (hd:p d) (k:Nat) : p (l.getD k d) := by
  induction h generalizing k with
  | nil => simpa only [List.getD_nil] using hd
  | cons hx hs ih =>
    cases k with
    | zero => exact hx
    | succ k => exact ih k

theorem dpa_nth_bounds (m n i k:Int) (hm:0<m) (hn:0≤n) :
    0≤Znth k (DPA m n i) 0 ∧ Znth k (DPA m n i) 0<m :=
  forall_nth_default (dp_properties m n i.toNat hm hn).2.2.1 0 ⟨by omega,hm⟩ k.toNat

theorem dpq_nth_bounds (m n i k:Int) (hm:0<m) (hn:0≤n) :
    0≤Znth k (DPQ m n i) 0 ∧ Znth k (DPQ m n i) 0<m :=
  forall_nth_default (dp_properties m n i.toNat hm hn).2.2.2 0 ⟨by omega,hm⟩ k.toNat

theorem qpartial_nth_bounds (m n i t k:Int) (hm:0<m) (hn:0≤n) :
    0≤Znth k (QPartial m n i t) 0 ∧ Znth k (QPartial m n i t) 0<m := by
  have hq:Forall (fun x => 0≤x ∧ x<m) (DPQ m n (i-1)):=
    (dp_properties m n (i-1).toNat hm hn).2.2.2
  exact forall_nth_default (q_after_properties (DPA m n (i-1)) i m n t.toNat hq hm).2 0 ⟨by omega,hm⟩ k.toNat

theorem rem_signed_bounds (x m:Int) (hm:0<m) : -m<Z.rem x m ∧ Z.rem x m<m := by
  have h1:=Int.tmod_lt_of_pos x hm
  have h2:=Int.tmod_lt_of_pos (-x) hm
  rw [Int.neg_tmod] at h2
  change -m<x.tmod m ∧ x.tmod m<m
  exact ⟨by omega,h1⟩

theorem rem_nonnegative (x m:Int) (hx:0≤x) : Z.rem x m=x%m := Int.tmod_eq_emod_of_nonneg hx
theorem quot_nonnegative (x y:Int) (hx:0≤x) (hy:0≤y) : Z.quot x y=x/y :=
  Int.tdiv_eq_ediv_of_nonneg hx
theorem pow2_bounds (k m:Int) (hm:0<m) : 0≤Pow2Mod k m ∧ Pow2Mod k m<m := mod_bounds _ m hm

theorem safe_product (a b m:Int) (ha:0≤a ∧ a<m) (hb:-m<b ∧ b<m) (hm:0<m ∧ m≤1000000000) :
    a*b≤9223372036854775807 ∧ -9223372036854775808≤a*b := by
  have h1:=mul_nonneg ha.1 (show 0≤b+m by omega)
  have h2:=mul_nonneg ha.1 (show 0≤m-b by omega)
  have h3:=mul_nonneg (show 0≤1000000000-a by omega) (show 0≤m by omega)
  constructor <;> nlinarith
end
end CF09P093
