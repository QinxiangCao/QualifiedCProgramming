import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_observation

namespace CF00P082
open AUXLib

def FirstOnePair (obs : List Int) (boundary : Int) : Prop :=
  0 ≤ boundary ∧ boundary+1 < Zlength obs ∧ Znth boundary obs 0 = 1 ∧
    Znth (boundary+1) obs 0 = 1 ∧ ∀ q, 0 ≤ q ∧ q < boundary →
      ¬(Znth q obs 0 = 1 ∧ Znth (q+1) obs 0 = 1)

theorem first_one_pair_unique {obs : List Int} {b1 b2 : Int}
    (h1 : FirstOnePair obs b1) (h2 : FirstOnePair obs b2) : b1=b2 := by
  by_contra he
  rcases lt_or_gt_of_ne he with hl | hl
  · exact h2.2.2.2.2 b1 ⟨h1.1, hl⟩ ⟨h1.2.2.1, h1.2.2.2.1⟩
  · exact h1.2.2.2.2 b2 ⟨h2.1, hl⟩ ⟨h2.2.2.1, h2.2.2.2.1⟩

theorem positive_nonnegative {xs : List Int} (h : Forall (fun x => 1 ≤ x) xs) :
    Forall (fun x => 0 ≤ x) xs := Forall.iff_forall_mem.mpr
  (fun x hx => le_trans (by decide) (Forall.iff_forall_mem.mp h x hx))

theorem positive_rest {x : Int} {xs : List Int} (h : Forall (fun x => 1 ≤ x) (x::xs)) :
    Forall (fun x => 1 ≤ x) xs := Forall.iff_forall_mem.mpr
  (fun y hy => Forall.iff_forall_mem.mp h y (List.mem_cons_of_mem _ hy))

theorem observation_tail_first {x : Int} {xs : List Int} (hx : 1 ≤ x) :
    Znth 0 (ObservationTail (x::xs)) 0 = 1 := by
  cases xs with
  | nil => change Znth 0 (IncreasingObservation x) 0 = 1; rw [increasing_read (by omega)]; rfl
  | cons y ys =>
    change Znth 0 (InternalObservation x ++ ObservationTail (y::ys)) 0 = 1
    rw [app_read_left (by rw [internal_length (by omega)]; omega), internal_read (by omega)]
    exact min_eq_left (by omega)

theorem internal_last {len : Int} (hl : 1 ≤ len) : Znth (len-1) (InternalObservation len) 0 = 1 := by
  rw [internal_read (by omega)]
  have he : len-(len-1)=1 := by omega
  rw [he, min_eq_right (by omega)]

theorem observation_first_pair {x y : Int} {xs : List Int}
    (hp : Forall (fun z => 1 ≤ z) (x::y::xs)) (hx : x ≠ 2) :
    FirstOnePair (ObservationTail (x::y::xs)) (x-1) := by
  have hxpos := Forall.iff_forall_mem.mp hp x List.mem_cons_self
  have hypos := Forall.iff_forall_mem.mp hp y (List.mem_cons_of_mem _ List.mem_cons_self)
  have hs := (positive_fold_bounds (positive_rest (positive_rest hp))).1
  have hlen := Zlength_nonneg xs
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [observation_tail_length (positive_nonnegative hp)]
    simp only [List.foldr_cons]; omega
  · change Znth (x-1) (InternalObservation x ++ ObservationTail (y::xs)) 0 = 1
    rw [app_read_left (by rw [internal_length (by omega)]; omega)]
    exact internal_last hxpos
  · change Znth (x-1+1) (InternalObservation x ++ ObservationTail (y::xs)) 0 = 1
    have he : x-1+1=x := by omega
    rw [he, app_Znth2 0 _ _ x (by rw [internal_length (by omega)]), internal_length (by omega), sub_self]
    exact observation_tail_first hypos
  · intro q hq hh
    change Znth q (InternalObservation x ++ ObservationTail (y::xs)) 0 = 1 ∧
      Znth (q+1) (InternalObservation x ++ ObservationTail (y::xs)) 0 = 1 at hh
    rw [app_read_left (by rw [internal_length (by omega)]; omega),
      app_read_left (q:=q+1) (by rw [internal_length (by omega)]; omega)] at hh
    exact internal_no_adjacent_ones (by omega) hq hh

theorem increasing_no_pair {len b : Int} (hl : 1 ≤ len) : ¬FirstOnePair (IncreasingObservation len) b := by
  intro h
  have hb := h.2.1
  rw [increasing_length (by omega)] at hb
  have hb0 := h.1
  exact increasing_no_adjacent_ones (by omega) ⟨h.2.2.1, h.2.2.2.1⟩

theorem observation_multi_ne_single {x y z : Int} {xs : List Int}
    (hp : Forall (fun w => 1 ≤ w) (x::y::xs)) (hx : x ≠ 2) (hz : 1 ≤ z) :
    ObservationTail (x::y::xs) ≠ ObservationTail [z] := by
  intro he
  have h := observation_first_pair hp hx
  rw [he] at h
  exact increasing_no_pair hz h

theorem observation_equal_first {x y a b : Int} {xs ys : List Int}
    (hp : Forall (fun w => 1 ≤ w) (x::y::xs)) (hq : Forall (fun w => 1 ≤ w) (a::b::ys))
    (hx : x ≠ 2) (ha : a ≠ 2)
    (he : ObservationTail (x::y::xs) = ObservationTail (a::b::ys)) : x=a := by
  have h1 := observation_first_pair hp hx
  have h2 := observation_first_pair hq ha
  rw [he] at h1
  have hh := first_one_pair_unique h1 h2
  omega

theorem canonical_tail_rest {x : Int} {xs : List Int} (h : CanonicalTail (x::xs)) : CanonicalTail xs := by
  intro q hq
  have hh := h (q+1) (by rw [Zlength_cons]; omega)
  rw [Znth_cons _ _ _ _ (by omega)] at hh
  have he : q+1-1=q := by omega
  simpa only [he] using hh

theorem canonical_tail_head {x y : Int} {xs : List Int} (h : CanonicalTail (x::y::xs)) : x ≠ 2 := by
  have hz := Zlength_nonneg xs
  have hh := h 0 (by simp only [Zlength_cons]; omega)
  simpa only [Znth0_cons] using hh

theorem observation_tail_nonempty {x : Int} {xs : List Int} (hp : Forall (fun z => 1 ≤ z) (x::xs)) :
    ObservationTail (x::xs) ≠ [] := by
  intro he
  have hl := observation_tail_length (positive_nonnegative hp)
  have hb := (positive_fold_bounds hp).1
  have hz := Zlength_nonneg xs
  rw [he, Zlength_nil] at hl
  rw [Zlength_cons] at hb
  omega

theorem observation_tail_injective {xs ys : List Int}
    (hp : Forall (fun z => 1 ≤ z) xs) (hq : Forall (fun z => 1 ≤ z) ys)
    (hc : CanonicalTail xs) (hd : CanonicalTail ys) (he : ObservationTail xs = ObservationTail ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (observation_tail_nonempty hq he.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (observation_tail_nonempty hp he)
    | cons y ys =>
      have hx := Forall.iff_forall_mem.mp hp x List.mem_cons_self
      have hy := Forall.iff_forall_mem.mp hq y List.mem_cons_self
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          have hl := congrArg (fun t : List Int => Zlength t) he
          change Zlength (IncreasingObservation x) = Zlength (IncreasingObservation y) at hl
          rw [increasing_length (by omega), increasing_length (by omega)] at hl
          rw [hl]
        | cons b bs =>
          exact False.elim (observation_multi_ne_single hq (canonical_tail_head hd) hx he.symm)
      | cons a aa =>
        cases ys with
        | nil => exact False.elim (observation_multi_ne_single hp (canonical_tail_head hc) hy he)
        | cons b bs =>
          have hxy := observation_equal_first hp hq (canonical_tail_head hc) (canonical_tail_head hd) he
          subst y
          have htail : ObservationTail (a::aa) = ObservationTail (b::bs) :=
            List.append_cancel_left he
          have hh := ih (positive_rest hp) (positive_rest hq) (canonical_tail_rest hc) (canonical_tail_rest hd) htail
          exact congrArg (x::·) hh

end CF00P082
