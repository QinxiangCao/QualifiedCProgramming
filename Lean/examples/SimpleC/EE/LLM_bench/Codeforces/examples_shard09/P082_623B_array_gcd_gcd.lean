import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_move
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factors
import Mathlib.Data.Int.GCD
namespace CF09P082
open AUXLib
noncomputable section

def FoldGcd (xs:List Int) : Int := xs.foldr (fun x y => (Int.gcd x y:Int)) 0

theorem fold_gcd_nonnegative (xs:List Int) : 0≤FoldGcd xs := by
  cases xs with
  | nil => exact le_refl _
  | cons x xs => exact Int.natCast_nonneg _

theorem fold_gcd_divides (xs:List Int) : Forall (fun x => FoldGcd xs∣x) xs := by
  induction xs with
  | nil => exact Forall.nil
  | cons x xs ih =>
    change Forall (fun y => (Int.gcd x (FoldGcd xs):Int)∣y) (x::xs)
    apply Forall.cons (Int.gcd_dvd_left x (FoldGcd xs))
    apply Forall.iff_forall_mem.mpr
    intro y hy
    exact dvd_trans (Int.gcd_dvd_right x (FoldGcd xs)) (Forall.iff_forall_mem.mp ih y hy)

theorem divides_fold_gcd {p:Int} {xs:List Int} (h:Forall (fun x => p∣x) xs) : p∣FoldGcd xs := by
  induction h with
  | nil => exact dvd_zero p
  | @cons x xs hx hs ih => exact Int.dvd_coe_gcd hx ih

theorem fold_gcd_positive {xs:List Int} (hne:xs≠[]) (hp:Forall (fun x => 0<x) xs) : 0<FoldGcd xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    have hx:=Forall.iff_forall_mem.mp hp x (List.mem_cons_self)
    have hg:=Int.gcd_pos_of_ne_zero_left (FoldGcd xs) (show x≠0 by omega)
    change 0<(Int.gcd x (FoldGcd xs):Int)
    exact_mod_cast hg

theorem positive_gcd_prime {xs:List Int} (hne:xs≠[]) (hx:Forall (fun x => 0<x) xs) :
    (∃g:Int,1<g ∧ IsPositiveGcd g xs) ↔ ∃p:Int,Prime p ∧ Forall (fun x => p∣x) xs := by
  have hpos:=fold_gcd_positive hne hx
  constructor
  · rintro ⟨g,hg,_,_,he⟩
    change g=FoldGcd xs at he
    have hn:(FoldGcd xs).toNat≠1:=by omega
    obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hn
    have hp':Prime (p:Int):=by simpa only [Prime,Int.toNat_natCast] using hp
    have hd:(p:Int)∣FoldGcd xs:=by
      have hh:((p:Int)∣((FoldGcd xs).toNat:Int)):=by exact_mod_cast hpd
      simpa only [Int.toNat_of_nonneg (by omega : 0≤FoldGcd xs)] using hh
    refine ⟨p,hp',Forall.iff_forall_mem.mpr ?_⟩
    intro x hx
    exact dvd_trans hd (Forall.iff_forall_mem.mp (fold_gcd_divides xs) x hx)
  · rintro ⟨p,hp,hd⟩
    have hpd:=divides_fold_gcd hd
    have hle:=Int.le_of_dvd hpos hpd
    have hp2:=prime_ge_two hp
    exact ⟨FoldGcd xs,by omega,⟨hpos,hne,rfl⟩⟩

theorem adjusted_length {kept delta result:List Int} (h:Adjusted kept delta result) :
    Zlength result=Zlength kept := by
  rcases h with ⟨hlen,hd,rfl⟩
  simp only [Zlength,List.length_map,List.length_zip,Int.ofNat_eq_coe] at hlen ⊢
  omega

theorem adjusted_positive {kept delta result:List Int} (h:Adjusted kept delta result)
    (hk:Forall (fun x => 2≤x) kept) : Forall (fun x => 0<x) result := by
  rcases h with ⟨hlen,hd,rfl⟩
  induction kept generalizing delta with
  | nil => exact Forall.nil
  | cons x xs ih =>
    cases delta with
    | nil => simp only [Zlength_nil,Zlength_cons] at hlen; have hh:=Zlength_nonneg xs; omega
    | cons d ds =>
      cases hk with
      | cons hx hxs =>
        cases hd with
        | cons hd hds =>
          have hlen':Zlength ds=Zlength xs:=by simp only [Zlength_cons] at hlen; omega
          exact Forall.cons (by change 0<x+d; rcases hd with rfl | rfl | rfl <;> omega) (ih hxs hlen' hds)
end
end CF09P082
