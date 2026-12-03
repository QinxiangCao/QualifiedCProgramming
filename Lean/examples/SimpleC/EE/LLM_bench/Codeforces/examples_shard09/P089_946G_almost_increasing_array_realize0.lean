import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_kept

namespace CF09P089
open AUXLib

theorem build_list {n : Int} (g : Int → Int) (hn : 0 ≤ n) :
    ∃ b : List Int, Zlength b=n ∧ ∀ i, 0 ≤ i ∧ i < n → Znth i b 0=g i := by
  refine ⟨List.ofFn (fun i : Fin n.toNat => g i.val), ?_, ?_⟩
  · simp only [Zlength, List.length_ofFn, Int.ofNat_eq_coe, Int.toNat_of_nonneg hn]
  · intro i hi
    unfold Znth
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega),
      List.getElem_ofFn, Option.getD_some]
    congr 1
    change (i.toNat : Int)=i
    omega

def PrefixMax (K : Int → Int) (s : List Int) (base i : Int) : Int :=
  s.foldr (fun x acc => if x ≤ i then max (K x) acc else acc) base

theorem prefixmax_mono (K : Int → Int) (s : List Int) (base : Int) {i j : Int}
    (h : i ≤ j) : PrefixMax K s base i ≤ PrefixMax K s base j := by
  induction s with
  | nil => exact le_refl _
  | cons x xs ih =>
    change (if x ≤ i then max (K x) (PrefixMax K xs base i) else PrefixMax K xs base i) ≤
      (if x ≤ j then max (K x) (PrefixMax K xs base j) else PrefixMax K xs base j)
    split_ifs <;> omega

theorem prefixmax_upper {K : Int → Int} {s : List Int} {base i v : Int} (hb : base ≤ v)
    (h : ∀ x ∈ s, x ≤ i → K x ≤ v) : PrefixMax K s base i ≤ v := by
  induction s with
  | nil => exact hb
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    change (if x ≤ i then max (K x) (PrefixMax K xs base i) else PrefixMax K xs base i) ≤ v
    split_ifs with hx
    · exact max_le (h x List.mem_cons_self hx) ht
    · exact ht

theorem prefixmax_lower {K : Int → Int} {s : List Int} {base i x : Int}
    (hx : x ∈ s) (hi : x ≤ i) : K x ≤ PrefixMax K s base i := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    change K x ≤ (if y ≤ i then max (K y) (PrefixMax K ys base i) else PrefixMax K ys base i)
    rcases List.mem_cons.mp hx with he | ht
    · subst y; rw [if_pos hi]; exact le_max_left _ _
    · have hh := ih ht
      split_ifs <;> omega

theorem inc_head_bound {s : List Int} {x : Int} (h : mono_inc s) (hx : x ∈ s) :
    Znth 0 s 0 ∈ s ∧ Znth 0 s 0 ≤ x := by
  obtain ⟨q,hq,he⟩ := member_index hx
  refine ⟨nth_member (by omega), ?_⟩
  by_cases hz : q=0
  · simpa only [hz] using le_of_eq he
  · have hh := h 0 q (by omega) (by omega) hq.2
    omega

theorem indexed_key_mono {s : List Int} {K : Int → Int} (h : mono_inc s)
    (hk : ∀ p q, 0 ≤ p → p < q → q < Zlength s → K (Znth p s 0) ≤ K (Znth q s 0))
    {x y : Int} (hx : x ∈ s) (hy : y ∈ s) (hxy : y ≤ x) : K y ≤ K x := by
  obtain ⟨p,hp,he⟩ := member_index hy
  obtain ⟨q,hq,hf⟩ := member_index hx
  rcases lt_trichotomy p q with hlt | heq | hgt
  · simpa only [he,hf] using hk p q hp.1 hlt hq.2
  · have hsame : x=y := by rw [←he,←hf,heq]
    rw [hsame]
  · have hh := h q p hq.1 hgt hp.2
    omega

theorem prefixmax_exact {s : List Int} {K : Int → Int} (h : mono_inc s)
    (hk : ∀ p q, 0 ≤ p → p < q → q < Zlength s → K (Znth p s 0) ≤ K (Znth q s 0))
    {x : Int} (hx : x ∈ s) : PrefixMax K s (K (Znth 0 s 0)) x=K x := by
  obtain ⟨hhead,hbound⟩ := inc_head_bound h hx
  apply le_antisymm
  · exact prefixmax_upper (indexed_key_mono h hk hx hhead hbound)
      (fun y hy hyx => indexed_key_mono h hk hx hy hyx)
  · exact prefixmax_lower hx (le_refl _)

theorem keep0_member {a s : List Int} (h : Keep0List a s) {x : Int} (hx : x ∈ s) :
    0 ≤ x ∧ x < Zlength a := by
  obtain ⟨q,hq,he⟩ := member_index hx
  simpa only [he] using h.2.1 q hq

theorem keep1_member {a s : List Int} {d x : Int} (h : Keep1List a d s) (hx : x ∈ s) :
    (0 ≤ x ∧ x < Zlength a) ∧ x ≠ d := by
  obtain ⟨q,hq,he⟩ := member_index hx
  simpa only [he] using h.2.2.1 q hq

theorem keep0_realize {a s : List Int} (h : Keep0List a s) :
    ∃ b, Zlength b=Zlength a ∧ mono_inc b ∧ DifferenceCount a b+Zlength s ≤ Zlength a := by
  let M := PrefixMax (KeyAt a) s (KeyAt a (Znth 0 s 0))
  obtain ⟨b,hlen,hread⟩ := build_list (fun i => i+M i) (Zlength_nonneg a)
  refine ⟨b,hlen,?_,?_⟩
  · apply (mono_inc_iff_adjacent b).mpr
    intro i hi hn
    rw [hlen] at hn
    rw [hread i (by omega), hread (i+1) (by omega)]
    have hm := prefixmax_mono (KeyAt a) s (KeyAt a (Znth 0 s 0)) (i:=i) (j:=i+1) (by omega)
    change M i ≤ M (i+1) at hm
    omega
  · apply count_agree_bound (inc_nodup h.1)
    intro x hx
    have hb := keep0_member h hx
    refine ⟨hb, ?_⟩
    rw [hread x hb]
    have hm : M x=KeyAt a x := prefixmax_exact h.1 h.2.2 hx
    rw [hm]
    unfold KeyAt
    omega

theorem increasing_to_keep0 {a b : List Int} (hlen : Zlength b=Zlength a) (h : mono_inc b) :
    ∃ s, Keep0List a s ∧ Zlength s=Zlength a-DifferenceCount a b := by
  obtain ⟨s,hinc,hcount,hmem⟩ := agree_set a b
  refine ⟨s, ⟨hinc, ?_, ?_⟩, hcount⟩
  · intro p hp
    exact ((hmem _).mp (nth_member hp)).1
  · intro p q hp hpq hq
    have hpr := (hmem _).mp (nth_member (show 0 ≤ p ∧ p < Zlength s by omega))
    have hqr := (hmem _).mp (nth_member (show 0 ≤ q ∧ q < Zlength s by omega))
    have hlt := hinc p q hp hpq hq
    have hgap := inc_gap h hpr.1.1 (le_of_lt hlt) (show Znth q s 0 < Zlength b by omega)
    unfold KeyAt
    omega

end CF09P089
