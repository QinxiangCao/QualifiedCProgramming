import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P082_1989E_distance_to_different_normalize

namespace CF00P082
open AUXLib

def IncreasingObservation (len : Int) : List Int := (List.range len.toNat).map (fun q : Nat => (q : Int)+1)
def DecreasingObservation (len : Int) : List Int := (List.range len.toNat).map (fun q : Nat => len-(q : Int))
def InternalObservation (len : Int) : List Int := (List.range len.toNat).map (fun q : Nat => min ((q : Int)+1) (len-(q : Int)))
def ObservationTail : List Int → List Int
  | [] => []
  | x::xs => match xs with
    | [] => IncreasingObservation x
    | _::_ => InternalObservation x ++ ObservationTail xs
def ProfileObservation : List Int → List Int
  | [] => []
  | x::xs => match xs with
    | [] => List.replicate x.toNat 0
    | _::_ => DecreasingObservation x ++ ObservationTail xs

theorem mapped_range_length (len : Int) (f : Nat → Int) (hl : 0 ≤ len) :
    Zlength ((List.range len.toNat).map f) = len := by
  simp only [Zlength, Int.ofNat_eq_coe, List.length_map, List.length_range, Int.toNat_of_nonneg hl]

theorem increasing_length {len : Int} (hl : 0 ≤ len) : Zlength (IncreasingObservation len) = len :=
  mapped_range_length len _ hl
theorem decreasing_length {len : Int} (hl : 0 ≤ len) : Zlength (DecreasingObservation len) = len :=
  mapped_range_length len _ hl
theorem internal_length {len : Int} (hl : 0 ≤ len) : Zlength (InternalObservation len) = len :=
  mapped_range_length len _ hl

theorem mapped_range_read {len q : Int} (f : Nat → Int) (hq : 0 ≤ q ∧ q < len) :
    Znth q ((List.range len.toNat).map f) 0 = f q.toNat := by
  have hi : q.toNat < ((List.range len.toNat).map f).length := by
    simp only [List.length_map, List.length_range]; omega
  simp only [Znth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    List.getElem_map, List.getElem_range]

theorem increasing_read {len q : Int} (hq : 0 ≤ q ∧ q < len) :
    Znth q (IncreasingObservation len) 0 = q+1 := by
  rw [IncreasingObservation, mapped_range_read _ hq, Int.toNat_of_nonneg hq.1]
theorem decreasing_read {len q : Int} (hq : 0 ≤ q ∧ q < len) :
    Znth q (DecreasingObservation len) 0 = len-q := by
  rw [DecreasingObservation, mapped_range_read _ hq, Int.toNat_of_nonneg hq.1]
theorem internal_read {len q : Int} (hq : 0 ≤ q ∧ q < len) :
    Znth q (InternalObservation len) 0 = min (q+1) (len-q) := by
  rw [InternalObservation, mapped_range_read _ hq, Int.toNat_of_nonneg hq.1]

theorem observation_tail_length {xs : List Int} (h : Forall (fun x => 0 ≤ x) xs) :
    Zlength (ObservationTail xs) = xs.foldr (·+·) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := Forall.iff_forall_mem.mp h x List.mem_cons_self
    have ht : Forall (fun x => 0 ≤ x) xs := Forall.iff_forall_mem.mpr
      (fun y hy => Forall.iff_forall_mem.mp h y (List.mem_cons_of_mem _ hy))
    cases xs with
    | nil => simpa only [ObservationTail, List.foldr_cons, List.foldr_nil, add_zero] using increasing_length hx
    | cons y ys =>
      change Zlength (InternalObservation x ++ ObservationTail (y::ys)) = x+(y::ys).foldr (·+·) 0
      rw [Zlength_app, internal_length hx, ih ht]

theorem profile_observation_length {xs : List Int} (h : Forall (fun x => 0 ≤ x) xs) :
    Zlength (ProfileObservation xs) = xs.foldr (·+·) 0 := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have hx := Forall.iff_forall_mem.mp h x List.mem_cons_self
    have ht : Forall (fun x => 0 ≤ x) xs := Forall.iff_forall_mem.mpr
      (fun y hy => Forall.iff_forall_mem.mp h y (List.mem_cons_of_mem _ hy))
    cases xs with
    | nil =>
      simp only [ProfileObservation, Zlength, Int.ofNat_eq_coe, List.length_replicate,
        Int.toNat_of_nonneg hx, List.foldr_cons, List.foldr_nil, add_zero]
    | cons y ys =>
      change Zlength (DecreasingObservation x ++ ObservationTail (y::ys)) = x+(y::ys).foldr (·+·) 0
      rw [Zlength_app, decreasing_length hx, observation_tail_length ht]

theorem observation_tail_normalize (xs : List Int) : ObservationTail (NormalizeTail xs) = ObservationTail xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hne := normalize_tail_nonempty (xs:=y::ys) (by simp only [List.cons_ne_nil, ne_eq, not_false_eq_true])
      change ObservationTail (if x=2 then 1::1::NormalizeTail (y::ys) else x::NormalizeTail (y::ys)) =
        InternalObservation x ++ ObservationTail (y::ys)
      split
      · rename_i hx
        rw [hx]
        cases he : NormalizeTail (y::ys) with
        | nil => exact False.elim (hne he)
        | cons z zs =>
          change [1] ++ ([1] ++ ObservationTail (z::zs)) = [1,1] ++ ObservationTail (y::ys)
          rw [←he, ih]; rfl
      · cases he : NormalizeTail (y::ys) with
        | nil => exact False.elim (hne he)
        | cons z zs =>
          change InternalObservation x ++ ObservationTail (z::zs) = InternalObservation x ++ ObservationTail (y::ys)
          rw [←he, ih]

theorem profile_observation_normalize (xs : List Int) :
    ProfileObservation (NormalizeProfile xs) = ProfileObservation xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hne := normalize_tail_nonempty (xs:=y::ys) (by simp only [List.cons_ne_nil, ne_eq, not_false_eq_true])
      change ProfileObservation (x::NormalizeTail (y::ys)) = DecreasingObservation x ++ ObservationTail (y::ys)
      cases he : NormalizeTail (y::ys) with
      | nil => exact False.elim (hne he)
      | cons z zs =>
        change DecreasingObservation x ++ ObservationTail (z::zs) = DecreasingObservation x ++ ObservationTail (y::ys)
        rw [←he, observation_tail_normalize]

theorem internal_no_adjacent_ones {len q : Int} (hl : 3 ≤ len) (hq : 0 ≤ q ∧ q < len-1) :
    ¬(Znth q (InternalObservation len) 0 = 1 ∧ Znth (q+1) (InternalObservation len) 0 = 1) := by
  rw [internal_read (by omega), internal_read (by omega)]
  intro hh
  rcases le_total (q+1) (len-q) with he | he
  · rw [min_eq_left he] at hh
    have hq0 : q=0 := by omega
    rw [hq0] at hh
    have he' : (0: Int)+1+1 ≤ len-(0+1) := by omega
    rw [min_eq_left he'] at hh
    omega
  · rw [min_eq_right he] at hh
    have he' : len-(q+1) ≤ q+1+1 := by omega
    rw [min_eq_right he'] at hh
    omega

theorem increasing_no_adjacent_ones {len q : Int} (hq : 0 ≤ q ∧ q < len-1) :
    ¬(Znth q (IncreasingObservation len) 0 = 1 ∧ Znth (q+1) (IncreasingObservation len) 0 = 1) := by
  rw [increasing_read (by omega), increasing_read (by omega)]
  omega

end CF00P082
