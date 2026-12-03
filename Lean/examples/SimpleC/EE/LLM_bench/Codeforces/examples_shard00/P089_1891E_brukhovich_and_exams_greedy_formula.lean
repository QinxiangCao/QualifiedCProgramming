import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_greedy_bounds

namespace CF00P089
open AUXLib
noncomputable section

theorem sum_map_succ (xs : List Int) :
    ListLib.sum (xs.map (fun x => x+1))=ListLib.sum xs+Zlength xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x+1)+ListLib.sum (xs.map (fun x => x+1))=(x+ListLib.sum xs)+Zlength (x::xs)
    rw [Zlength_cons,ih]
    omega

theorem greedy_remaining_nonnegative {xs : List Int} {next budget initial remaining sadness : Int}
    (hb : 0 ≤ budget) (hg : GreedyBlockState xs next budget initial remaining sadness) :
    0 ≤ remaining := by
  by_cases he : next=0
  · have hr := hg.2.1
    rw [he,show sublist 0 0 xs=[] from rfl] at hr
    change remaining=budget-0 at hr
    omega
  · have hnext := hg.1
    have hf := hg.2.2.2 (next-1) (by omega)
    have hs := prefix_sum_step (xs:=xs) (i:=next-1) (by omega)
    rw [show next-1+1=next by omega] at hs
    have hr := hg.2.1
    omega

theorem greedy_final_formula {xs : List Int} {next k use base remaining sadness out : Int}
    (hg : GreedyBlockState xs next (k-use) (base-2*use) remaining sadness)
    (hr : 0 ≤ remaining) (hf : FinalBudgetResult remaining sadness out) :
    out=max 0 (base-k-use-next) := by
  have hn := hg.1
  have hlen : Zlength (sublist 0 next xs)=next := ListLib.Zlength_sublist0 next xs hn
  have hsum := sum_map_succ (sublist 0 next xs)
  rw [hlen] at hsum
  have hv := hg.2.2.1
  have hb := hg.2.1
  unfold FinalBudgetResult at hf
  omega

theorem sum_lower_bound {xs : List Int} {c : Int}
    (h : Forall (fun x => c ≤ x) xs) : Zlength xs*c ≤ ListLib.sum xs := by
  induction h with
  | nil => simp only [Zlength_nil,zero_mul,ListLib.sum,AUXLib.sum,List.foldr_nil,le_refl]
  | @cons x xs hx hxs ih =>
    change Zlength (x::xs)*c ≤ x+ListLib.sum xs
    rw [Zlength_cons,add_mul,one_mul]
    omega

theorem increasing_prefix_growth {xs : List Int} {lo hi : Int}
    (hm : ListLib.increasing xs) (hb : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength xs) :
    ListLib.sum (sublist 0 lo xs)+(hi-lo)*Znth lo xs 0 ≤ ListLib.sum (sublist 0 hi xs) := by
  have hmono := (mono_nondec_iff_increasing xs).mpr hm
  have hlen : Zlength (sublist lo hi xs)=hi-lo := ListLib.Zlength_sublist lo hi xs hb hh
  have hlow : Forall (fun x => Znth lo xs 0 ≤ x) (sublist lo hi xs) := by
    apply (Forall_Znth (fun x => Znth lo xs 0 ≤ x) 0 (sublist lo hi xs)).mpr
    intro i hi'
    rw [hlen] at hi'
    rw [Znth_sublist 0 lo i hi xs hb.1 hi']
    apply hmono
    all_goals omega
  have hsum := sum_lower_bound hlow
  rw [hlen] at hsum
  have hsplit := sublist_split 0 hi lo xs (by omega) (by omega)
  have happ : ListLib.sum (sublist 0 lo xs++sublist lo hi xs)=ListLib.sum (sublist 0 lo xs)+ListLib.sum (sublist lo hi xs) := sum_app _ _
  rw [hsplit,happ]
  omega

end
end CF00P089
