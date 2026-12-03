import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import ListLib.General.Length

namespace SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_lib
open AUXLib

-- These predicates match median_lib.v, including both middle order statistics.
def MedianTwice (a b : List Int) (result : Int) : Prop :=
  let xs := a ++ b
  ∃ lower upper, lower ∈ xs ∧ upper ∈ xs ∧
    Zlength (xs.filter (fun x => x < lower)) ≤ (Zlength xs - 1) / 2 ∧
    (Zlength xs - 1) / 2 < Zlength (xs.filter (fun x => x ≤ lower)) ∧
    Zlength (xs.filter (fun x => x < upper)) ≤ Zlength xs / 2 ∧
    Zlength xs / 2 < Zlength (xs.filter (fun x => x ≤ upper)) ∧
    result = lower + upper

def SearchBounds (a b : List Int) (lo hi : Int) : Prop :=
  let m := Zlength a
  let n := Zlength b
  let h := (m + n + 1) / 2
  (0 ≤ lo ∧ lo ≤ m) ∧ (0 ≤ hi ∧ hi ≤ m) ∧ lo ≤ hi + 1 ∧
    (lo = 0 ∨ Znth (lo-1) a 0 < Znth (h-lo) b 0) ∧
    (hi = m ∨ Znth (h-hi-1) b 0 < Znth hi a 0)

def PartitionLeft (a b : List Int) (i j l : Int) : Prop :=
  (i = 0 ∧ l = Znth (j-1) b 0) ∨
  (j = 0 ∧ l = Znth (i-1) a 0) ∨
  (0 < i ∧ 0 < j ∧ l = max (Znth (i-1) a 0) (Znth (j-1) b 0))

def PartitionRight (a b : List Int) (i j r : Int) : Prop :=
  (i = Zlength a ∧ r = Znth j b 0) ∨
  (j = Zlength b ∧ r = Znth i a 0) ∨
  (i < Zlength a ∧ j < Zlength b ∧ r = min (Znth i a 0) (Znth j b 0))

def PartitionOK (a b : List Int) (i j : Int) : Prop :=
  (i = 0 ∨ j = Zlength b ∨ Znth (i-1) a 0 ≤ Znth j b 0) ∧
  (j = 0 ∨ i = Zlength a ∨ Znth (j-1) b 0 ≤ Znth i a 0)

def MedianPrefix (a b : List Int) (i j : Int) : List Int :=
  sublist 0 i a ++ sublist 0 j b

def MedianSuffix (a b : List Int) (i j : Int) : List Int :=
  sublist i (Zlength a) a ++ sublist j (Zlength b) b

set_option maxHeartbeats 1000000

theorem median_filter_le (f : Int → Bool) (xs : List Int) : Zlength (xs.filter f) ≤ Zlength xs := by
  have h := List.length_filter_le f xs
  simpa only [Zlength] using (Int.ofNat_le.mpr h)

theorem median_filter_all (f : Int → Bool) (xs : List Int)
    (h : ∀ x ∈ xs, f x = true) : xs.filter f = xs := by
  exact List.filter_eq_self.mpr h

theorem median_filter_none (f : Int → Bool) (xs : List Int)
    (h : ∀ x ∈ xs, f x = false) : xs.filter f = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  rw [h x hx]
  decide

theorem median_filter_strict (f : Int → Bool) (xs : List Int) (v : Int)
    (hv : v ∈ xs) (hf : f v = false) : Zlength (xs.filter f) < Zlength xs := by
  induction xs with
  | nil => simp only [List.not_mem_nil] at hv
  | cons a xs ih =>
    rcases List.mem_cons.mp hv with he | ht
    · subst a
      simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte, Zlength_cons]
      have := median_filter_le f xs
      omega
    · have hh := ih ht
      cases ha : f a <;> simp only [List.filter_cons, ha, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, Zlength_cons] <;> omega

theorem median_filter_positive (f : Int → Bool) (xs : List Int) (v : Int)
    (hv : v ∈ xs) (hf : f v = true) : 0 < Zlength (xs.filter f) := by
  have hm : v ∈ xs.filter f := List.mem_filter.mpr ⟨hv,hf⟩
  have hn : xs.filter f ≠ [] := by intro he; rw [he] at hm; exact List.not_mem_nil hm
  have := List.length_pos_iff.mpr hn
  change 0 < ((xs.filter f).length : Int)
  omega

theorem median_last_rank (p s : List Int) (v : Int)
    (hp : ∀ x ∈ p, x≤v) (hs : ∀ x ∈ s, v≤x) (hv : v∈p) :
    Zlength ((p++s).filter (fun x => x<v)) ≤ Zlength p-1 ∧
    Zlength p-1 < Zlength ((p++s).filter (fun x => x≤v)) := by
  have he := median_filter_none (fun x => decide (x<v)) s (by intro x hx; simp only [decide_eq_false_iff_not]; have := hs x hx; omega)
  have hf := median_filter_all (fun x => decide (x≤v)) p (by intro x hx; exact decide_eq_true (hp x hx))
  have ht := median_filter_strict (fun x => decide (x<v)) p v hv (by simp only [lt_self_iff_false, decide_false])
  have hn := Zlength_nonneg (s.filter (fun x => decide (x≤v)))
  simp only [List.filter_append, Zlength_app, he, hf, Zlength_nil]
  omega

theorem median_first_rank (p s : List Int) (v : Int)
    (hp : ∀ x ∈ p, x≤v) (hs : ∀ x ∈ s, v≤x) (hv : v∈s) :
    Zlength ((p++s).filter (fun x => x<v)) ≤ Zlength p ∧
    Zlength p < Zlength ((p++s).filter (fun x => x≤v)) := by
  have he := median_filter_none (fun x => decide (x<v)) s (by intro x hx; simp only [decide_eq_false_iff_not]; have := hs x hx; omega)
  have hf := median_filter_all (fun x => decide (x≤v)) p (by intro x hx; exact decide_eq_true (hp x hx))
  have ht := median_filter_positive (fun x => decide (x≤v)) s v hv (by simp only [le_refl, decide_true])
  have hn := median_filter_le (fun x => decide (x<v)) p
  simp only [List.filter_append, Zlength_app, he, hf, Zlength_nil]
  omega

theorem median_nth_in (xs : List Int) (k : Int) (hk : 0≤k ∧ k<Zlength xs) : Znth k xs 0 ∈ xs := by
  have hn : k.toNat < xs.length := by change 0≤k ∧ k<(xs.length:Int) at hk; omega
  unfold Znth
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  exact List.getElem_mem hn

private theorem median_sublist_length (lo hi : Int) (xs : List Int)
    (hl : 0≤lo ∧ lo≤hi) (hh : hi≤Zlength xs) : Zlength (sublist lo hi xs)=hi-lo :=
  ListLib.Zlength_sublist lo hi xs hl hh

theorem median_sublist_in (xs : List Int) (lo hi k : Int)
    (hl : 0≤lo ∧ lo≤k) (hh : k<hi ∧ hi≤Zlength xs) : Znth k xs 0 ∈ sublist lo hi xs := by
  have he := Znth_sublist 0 lo (k-lo) hi xs hl.1 (by omega)
  rw [show k-lo+lo=k from by omega] at he
  rw [← he]
  apply median_nth_in
  rw [median_sublist_length lo hi xs (by omega) (by omega)]
  omega

theorem median_sublist_bound (xs : List Int) (lo hi v : Int)
    (hl : 0≤lo ∧ lo≤hi) (hh : hi≤Zlength xs)
    (hk : ∀ k, lo≤k ∧ k<hi → Znth k xs 0≤v) : ∀ x ∈ sublist lo hi xs, x≤v := by
  have hf : Forall (fun x => x≤v) (sublist lo hi xs) := by
    apply (Forall_Znth _ 0 _).mpr
    intro k hr
    rw [median_sublist_length lo hi xs hl hh] at hr
    rw [Znth_sublist 0 lo k hi xs hl.1 hr]
    exact hk (k+lo) (by omega)
  exact Forall.iff_forall_mem.mp hf

theorem median_sublist_lower (xs : List Int) (lo hi v : Int)
    (hl : 0≤lo ∧ lo≤hi) (hh : hi≤Zlength xs)
    (hk : ∀ k, lo≤k ∧ k<hi → v≤Znth k xs 0) : ∀ x ∈ sublist lo hi xs, v≤x := by
  have hf : Forall (fun x => v≤x) (sublist lo hi xs) := by
    apply (Forall_Znth _ 0 _).mpr
    intro k hr
    rw [median_sublist_length lo hi xs hl hh] at hr
    rw [Znth_sublist 0 lo k hi xs hl.1 hr]
    exact hk (k+lo) (by omega)
  exact Forall.iff_forall_mem.mp hf

theorem median_search_nonempty (a b : List Int) (lo hi : Int) (h : SearchBounds a b lo hi) : lo≤hi := by
  rcases h with ⟨hl,hh,hgap,hleft,hright⟩
  by_contra hn
  have he : lo-1=hi := by omega
  have he' : (Zlength a+Zlength b+1)/2-lo=(Zlength a+Zlength b+1)/2-hi-1 := by omega
  rcases hleft with hleft|hleft
  · omega
  rcases hright with hright|hright
  · omega
  rw [he,he'] at hleft
  omega

theorem median_left_bounds (a b : List Int) (i j l : Int)
    (ha : increasing a) (hb : increasing b) (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b)
    (hpos : 0<i+j) (hok : PartitionOK a b i j) (hv : PartitionLeft a b i j l) :
    (∀ x ∈ MedianPrefix a b i j, x≤l) ∧
    (∀ x ∈ MedianSuffix a b i j, l≤x) ∧ l ∈ MedianPrefix a b i j := by
  have ha := (mono_nondec_iff_increasing a).mpr ha
  have hb := (mono_nondec_iff_increasing b).mpr hb
  have hc1 : 0<i → j<Zlength b → Znth (i-1) a 0≤Znth j b 0 := by
    intro h1 h2
    rcases hok.1 with h|h|h <;> omega
  have hc2 : 0<j → i<Zlength a → Znth (j-1) b 0≤Znth i a 0 := by
    intro h1 h2
    rcases hok.2 with h|h|h <;> omega
  have bounds : (∀ k, 0≤k ∧ k<i → Znth k a 0≤l) ∧
      (∀ k, 0≤k ∧ k<j → Znth k b 0≤l) ∧
      (∀ k, i≤k ∧ k<Zlength a → l≤Znth k a 0) ∧
      (∀ k, j≤k ∧ k<Zlength b → l≤Znth k b 0) := by
    rcases hv with ⟨he,rfl⟩|⟨he,rfl⟩|⟨hip,hjp,rfl⟩
    all_goals refine ⟨?_,?_,?_,?_⟩
    all_goals intro k hk
    all_goals try have ha985 := ha k (i-1) (by omega) (by omega) (by omega)
    all_goals try have ha1061 := ha (i-1) k (by omega) (by omega) (by omega)
    all_goals try have ha1138 := ha i k (by omega) (by omega) (by omega)
    all_goals try have ha1211 := ha k i (by omega) (by omega) (by omega)
    all_goals try have hb1284 := hb k (j-1) (by omega) (by omega) (by omega)
    all_goals try have hb1361 := hb (j-1) k (by omega) (by omega) (by omega)
    all_goals try have hb1438 := hb j k (by omega) (by omega) (by omega)
    all_goals try have hb1511 := hb k j (by omega) (by omega) (by omega)
    all_goals try have hc := hc1 (by omega) (by omega)
    all_goals try have hc := hc2 (by omega) (by omega)
    all_goals omega
  rcases bounds with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact median_sublist_bound a 0 i _ (by omega) (by omega) h1 x hx
    · exact median_sublist_bound b 0 j _ (by omega) (by omega) h2 x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact median_sublist_lower a i (Zlength a) _ hi (by omega) h3 x hx
    · exact median_sublist_lower b j (Zlength b) _ hj (by omega) h4 x hx
  · rcases hv with ⟨he,rfl⟩|⟨he,rfl⟩|⟨hip,hjp,rfl⟩
    · exact List.mem_append.mpr (Or.inr (median_sublist_in b _ _ (j-1) (by omega) (by omega)))
    · exact List.mem_append.mpr (Or.inl (median_sublist_in a _ _ (i-1) (by omega) (by omega)))
    · by_cases he : Znth (i-1) a 0 ≤ Znth (j-1) b 0
      · rw [max_eq_right he]
        exact List.mem_append.mpr (Or.inr (median_sublist_in b 0 j (j-1) (by omega) (by omega)))
      · rw [max_eq_left (by omega)]
        exact List.mem_append.mpr (Or.inl (median_sublist_in a 0 i (i-1) (by omega) (by omega)))

theorem median_right_bounds (a b : List Int) (i j r : Int)
    (ha : increasing a) (hb : increasing b) (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b)
    (hpos : i+j<Zlength a+Zlength b) (hok : PartitionOK a b i j) (hv : PartitionRight a b i j r) :
    (∀ x ∈ MedianPrefix a b i j, x≤r) ∧
    (∀ x ∈ MedianSuffix a b i j, r≤x) ∧ r ∈ MedianSuffix a b i j := by
  have ha := (mono_nondec_iff_increasing a).mpr ha
  have hb := (mono_nondec_iff_increasing b).mpr hb
  have hc1 : 0<i → j<Zlength b → Znth (i-1) a 0≤Znth j b 0 := by
    intro h1 h2
    rcases hok.1 with h|h|h <;> omega
  have hc2 : 0<j → i<Zlength a → Znth (j-1) b 0≤Znth i a 0 := by
    intro h1 h2
    rcases hok.2 with h|h|h <;> omega
  have bounds : (∀ k, 0≤k ∧ k<i → Znth k a 0≤r) ∧
      (∀ k, 0≤k ∧ k<j → Znth k b 0≤r) ∧
      (∀ k, i≤k ∧ k<Zlength a → r≤Znth k a 0) ∧
      (∀ k, j≤k ∧ k<Zlength b → r≤Znth k b 0) := by
    rcases hv with ⟨he,rfl⟩|⟨he,rfl⟩|⟨hip,hjp,rfl⟩
    all_goals refine ⟨?_,?_,?_,?_⟩
    all_goals intro k hk
    all_goals try have ha3732 := ha k (i-1) (by omega) (by omega) (by omega)
    all_goals try have ha3809 := ha (i-1) k (by omega) (by omega) (by omega)
    all_goals try have ha3886 := ha i k (by omega) (by omega) (by omega)
    all_goals try have ha3959 := ha k i (by omega) (by omega) (by omega)
    all_goals try have hb4032 := hb k (j-1) (by omega) (by omega) (by omega)
    all_goals try have hb4109 := hb (j-1) k (by omega) (by omega) (by omega)
    all_goals try have hb4186 := hb j k (by omega) (by omega) (by omega)
    all_goals try have hb4259 := hb k j (by omega) (by omega) (by omega)
    all_goals try have hc := hc1 (by omega) (by omega)
    all_goals try have hc := hc2 (by omega) (by omega)
    all_goals omega
  rcases bounds with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact median_sublist_bound a 0 i _ (by omega) (by omega) h1 x hx
    · exact median_sublist_bound b 0 j _ (by omega) (by omega) h2 x hx
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact median_sublist_lower a i (Zlength a) _ hi (by omega) h3 x hx
    · exact median_sublist_lower b j (Zlength b) _ hj (by omega) h4 x hx
  · rcases hv with ⟨he,rfl⟩|⟨he,rfl⟩|⟨hip,hjp,rfl⟩
    · exact List.mem_append.mpr (Or.inr (median_sublist_in b _ _ (j) (by omega) (by omega)))
    · exact List.mem_append.mpr (Or.inl (median_sublist_in a _ _ (i) (by omega) (by omega)))
    · by_cases he : Znth (i) a 0 ≤ Znth (j) b 0
      · rw [min_eq_left he]
        exact List.mem_append.mpr (Or.inl (median_sublist_in a i (Zlength a) i (by omega) (by omega)))
      · rw [min_eq_right (by omega)]
        exact List.mem_append.mpr (Or.inr (median_sublist_in b j (Zlength b) j (by omega) (by omega)))

theorem median_prefix_length (a b : List Int) (i j : Int)
    (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b) : Zlength (MedianPrefix a b i j)=i+j := by
  unfold MedianPrefix
  rw [Zlength_app, median_sublist_length 0 i a (by omega) hi.2, median_sublist_length 0 j b (by omega) hj.2]
  omega

theorem median_cut_permutation (a b : List Int) (i j : Int)
    (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b) :
    (a++b).Perm (MedianPrefix a b i j ++ MedianSuffix a b i j) := by
  have hea : sublist 0 i a ++ sublist i (Zlength a) a = a := by
    rw [← sublist_split 0 (Zlength a) i a (by omega) (by omega), sublist_self a (Zlength a) rfl]
  have heb : sublist 0 j b ++ sublist j (Zlength b) b = b := by
    rw [← sublist_split 0 (Zlength b) j b (by omega) (by omega), sublist_self b (Zlength b) rfl]
  conv_lhs => rw [← hea, ← heb]
  unfold MedianPrefix MedianSuffix
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := sublist i (Zlength a) a) (l₂ := sublist 0 j b)).append_right
      (sublist j (Zlength b) b)).append_left (sublist 0 i a)

theorem median_count_perm (f : Int → Bool) (xs ys : List Int) (h : xs.Perm ys) :
    Zlength (xs.filter f)=Zlength (ys.filter f) := by
  exact congrArg (fun n : Nat => (n:Int)) (h.filter f).length_eq

theorem median_partition_odd (a b : List Int) (i j l : Int)
    (ha : increasing a) (hb : increasing b) (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b)
    (hp : 0<i+j) (ht : Zlength a+Zlength b=2*(i+j)-1)
    (hok : PartitionOK a b i j) (hl : PartitionLeft a b i j l) : MedianTwice a b (2*l) := by
  obtain ⟨hpl,hsl,hin⟩ := median_left_bounds a b i j l ha hb hi hj hp hok hl
  obtain ⟨hlt,hle⟩ := median_last_rank _ _ l hpl hsl hin
  have hperm := median_cut_permutation a b i j hi hj
  have hlen := median_prefix_length a b i j hi hj
  have he1 := median_count_perm (fun x => decide (x<l)) _ _ hperm
  have he2 := median_count_perm (fun x => decide (x≤l)) _ _ hperm
  have hm : l ∈ a++b := hperm.mem_iff.mpr (List.mem_append.mpr (Or.inl hin))
  have htotal : Zlength (a++b)=2*(i+j)-1 := by simpa only [Zlength_app] using ht
  exact ⟨l,l,hm,hm,by omega,by omega,by omega,by omega,by omega⟩

theorem median_partition_even (a b : List Int) (i j l r : Int)
    (ha : increasing a) (hb : increasing b) (hi : 0≤i ∧ i≤Zlength a) (hj : 0≤j ∧ j≤Zlength b)
    (hp : 0<i+j) (ht : Zlength a+Zlength b=2*(i+j))
    (hok : PartitionOK a b i j) (hl : PartitionLeft a b i j l) (hr : PartitionRight a b i j r) : MedianTwice a b (l+r) := by
  obtain ⟨hpl,hsl,hinl⟩ := median_left_bounds a b i j l ha hb hi hj hp hok hl
  obtain ⟨hpr,hsr,hinr⟩ := median_right_bounds a b i j r ha hb hi hj (by omega) hok hr
  obtain ⟨hltl,hlel⟩ := median_last_rank _ _ l hpl hsl hinl
  obtain ⟨hltr,hler⟩ := median_first_rank _ _ r hpr hsr hinr
  have hperm := median_cut_permutation a b i j hi hj
  have hlen := median_prefix_length a b i j hi hj
  have he1 := median_count_perm (fun x => decide (x<l)) _ _ hperm
  have he2 := median_count_perm (fun x => decide (x≤l)) _ _ hperm
  have he3 := median_count_perm (fun x => decide (x<r)) _ _ hperm
  have he4 := median_count_perm (fun x => decide (x≤r)) _ _ hperm
  have hml : l ∈ a++b := hperm.mem_iff.mpr (List.mem_append.mpr (Or.inl hinl))
  have hmr : r ∈ a++b := hperm.mem_iff.mpr (List.mem_append.mpr (Or.inr hinr))
  have htotal : Zlength (a++b)=2*(i+j) := by simpa only [Zlength_app] using ht
  exact ⟨l,r,hml,hmr,by omega,by omega,by omega,by omega,rfl⟩

theorem median_twice_swap (a b : List Int) (r : Int) (h : MedianTwice b a r) : MedianTwice a b r := by
  rcases h with ⟨l,u,hml,hmu,h1,h2,h3,h4,hr⟩
  have hp : (a++b).Perm (b++a) := List.perm_append_comm
  have he1 := median_count_perm (fun x => decide (x<l)) _ _ hp
  have he2 := median_count_perm (fun x => decide (x≤l)) _ _ hp
  have he3 := median_count_perm (fun x => decide (x<u)) _ _ hp
  have he4 := median_count_perm (fun x => decide (x≤u)) _ _ hp
  have hlen : Zlength (a++b)=Zlength (b++a) := by simp only [Zlength_app]; omega
  exact ⟨l,u,hp.mem_iff.mpr hml,hp.mem_iff.mpr hmu,by omega,by omega,by omega,by omega,hr⟩

end SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays.median_lib
namespace SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays
export median_lib (MedianTwice SearchBounds PartitionLeft PartitionRight PartitionOK)
end SimpleC.EE.LLM_bench.Algorithms.median_two_sorted_arrays
