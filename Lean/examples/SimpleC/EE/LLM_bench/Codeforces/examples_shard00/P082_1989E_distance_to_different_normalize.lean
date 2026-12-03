import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_core

namespace CF00P082
open AUXLib

def NormalizeTail : List Int → List Int
  | [] => []
  | x::xs => match xs with
    | [] => [x]
    | _::_ => if x = 2 then 1::1::NormalizeTail xs else x::NormalizeTail xs
def NormalizeProfile : List Int → List Int
  | [] => []
  | x::xs => x::NormalizeTail xs

theorem normalize_tail_nonempty {xs : List Int} (h : xs ≠ []) : NormalizeTail xs ≠ [] := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs =>
    cases xs with
    | nil => simp only [NormalizeTail, List.cons_ne_nil, ne_eq, not_false_eq_true]
    | cons y ys => simp only [NormalizeTail]; split <;> simp only [List.cons_ne_nil, ne_eq, not_false_eq_true]

theorem normalize_tail_sum (xs : List Int) :
    (NormalizeTail xs).foldr (·+·) 0 = xs.foldr (·+·) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [NormalizeTail]
      split
      · rename_i he
        simp only [List.foldr_cons]
        change 1+(1+(NormalizeTail (y::ys)).foldr (·+·) 0) = x+(y+ys.foldr (·+·) 0)
        rw [ih]; simp only [List.foldr_cons]; omega
      · change x+(NormalizeTail (y::ys)).foldr (·+·) 0 = x+(y::ys).foldr (·+·) 0
        rw [ih]

theorem normalize_tail_length (xs : List Int) : Zlength xs ≤ Zlength (NormalizeTail xs) := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact le_refl _
    | cons y ys =>
      change Zlength (x::y::ys) ≤ Zlength (if x=2 then 1::1::NormalizeTail (y::ys) else x::NormalizeTail (y::ys))
      split <;> simp only [Zlength_cons] at ih ⊢ <;> omega

theorem normalize_tail_bounds {n : Int} {xs : List Int} (hn : 1 ≤ n)
    (h : Forall (fun x => 1 ≤ x ∧ x ≤ n) xs) :
    Forall (fun x => 1 ≤ x ∧ x ≤ n) (NormalizeTail xs) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    have hx := Forall.iff_forall_mem.mp h x List.mem_cons_self
    have ht : Forall (fun x => 1 ≤ x ∧ x ≤ n) xs := Forall.iff_forall_mem.mpr
      (fun y hy => Forall.iff_forall_mem.mp h y (List.mem_cons_of_mem _ hy))
    have hit := ih ht
    cases xs with
    | nil => exact h
    | cons y ys =>
      change Forall _ (if x=2 then 1::1::NormalizeTail (y::ys) else x::NormalizeTail (y::ys))
      split <;> apply Forall.iff_forall_mem.mpr
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with he | he | he
        · subst z; exact ⟨by decide, hn⟩
        · subst z; exact ⟨by decide, hn⟩
        · exact Forall.iff_forall_mem.mp hit z he
      · intro z hz
        rcases List.mem_cons.mp hz with he | he
        · simpa only [he] using hx
        · exact Forall.iff_forall_mem.mp hit z he

def CanonicalTail (xs : List Int) : Prop :=
  ∀ q : Int, 0 ≤ q ∧ q < Zlength xs-1 → Znth q xs 0 ≠ 2

theorem canonical_tail_cons {x : Int} {xs : List Int} (hx : x ≠ 2) (ht : CanonicalTail xs) :
    CanonicalTail (x::xs) := by
  intro q hq
  by_cases he : q = 0
  · simpa only [he, Znth0_cons] using hx
  · have hqpos : 0 < q := by omega
    rw [Znth_cons _ _ _ _ hqpos]
    apply ht
    rw [Zlength_cons] at hq
    omega

theorem normalize_tail_canonical (xs : List Int) : CanonicalTail (NormalizeTail xs) := by
  induction xs with
  | nil => intro q hq; change 0 ≤ q ∧ q < 0-1 at hq; omega
  | cons x xs ih =>
    cases xs with
    | nil => intro q hq; change 0 ≤ q ∧ q < 1-1 at hq; omega
    | cons y ys =>
      change CanonicalTail (if x=2 then 1::1::NormalizeTail (y::ys) else x::NormalizeTail (y::ys))
      split
      · exact canonical_tail_cons (by decide) (canonical_tail_cons (by decide) ih)
      · rename_i hx; exact canonical_tail_cons hx ih

theorem normalize_profile_sum (xs : List Int) :
    (NormalizeProfile xs).foldr (·+·) 0 = xs.foldr (·+·) 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => exact congrArg (x+·) (normalize_tail_sum xs)

theorem normalize_profile_length (xs : List Int) : Zlength xs ≤ Zlength (NormalizeProfile xs) := by
  cases xs with
  | nil => exact le_refl _
  | cons x xs =>
    change Zlength (x::xs) ≤ Zlength (x::NormalizeTail xs)
    simp only [Zlength_cons]
    have h := normalize_tail_length xs
    omega

theorem normalize_profile_canonical {n k : Int} {xs : List Int} (hn : 1 ≤ n)
    (hs : xs.foldr (·+·) 0 = n) (hk : k ≤ Zlength xs)
    (hb : Forall (fun x => 1 ≤ x ∧ x ≤ n) xs) :
    P082CanonicalProfile n k (NormalizeProfile xs) := by
  refine ⟨(normalize_profile_sum xs).trans hs, le_trans hk (normalize_profile_length xs), ?_, ?_⟩
  · cases xs with
    | nil => exact hb
    | cons x xs =>
      have hx := Forall.iff_forall_mem.mp hb x List.mem_cons_self
      have ht := normalize_tail_bounds hn (Forall.iff_forall_mem.mpr
        (fun y hy => Forall.iff_forall_mem.mp hb y (List.mem_cons_of_mem _ hy)))
      apply Forall.iff_forall_mem.mpr
      intro y hy
      rcases List.mem_cons.mp hy with he | he
      · simpa only [he] using hx
      · exact Forall.iff_forall_mem.mp ht y he
  · intro q hq
    cases xs with
    | nil => change 1 ≤ q ∧ q < 0-1 at hq; omega
    | cons x xs =>
      change Znth q (x::NormalizeTail xs) 0 ≠ 2
      rw [Znth_cons _ _ _ _ (by omega)]
      apply normalize_tail_canonical
      change 1 ≤ q ∧ q < Zlength (x::NormalizeTail xs)-1 at hq
      rw [Zlength_cons] at hq
      omega

end CF00P082
