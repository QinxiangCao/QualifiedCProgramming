import SumLib.Sum
import AUXLib.ListLib
import ListLib.General.Length

namespace SumLib

open AUXLib
universe u v

def Zrange_aux (low : Int) : Nat -> List Int
  | 0 => []
  | n + 1 => low :: Zrange_aux (low + 1) n

def Zrange (low high : Int) : List Int := Zrange_aux low (high - low).toNat

theorem In_Zrange_aux (n : Nat) (low x : Int) :
    x ∈ Zrange_aux low n ↔ low ≤ x ∧ x < low + Int.ofNat n := by
  induction n generalizing low with
  | zero => simp [Zrange_aux]
  | succ n ih =>
      simp only [Zrange_aux, List.mem_cons, ih, Int.ofNat_eq_coe]
      omega

theorem In_Zrange (low high x : Int) :
    (low ≤ x ∧ x < high) ↔ x ∈ Zrange low high := by
  rw [Zrange, In_Zrange_aux]
  simp only [Int.ofNat_eq_coe]
  omega

theorem NoDup_Zrange_aux (n : Nat) (low : Int) : (Zrange_aux low n).Nodup := by
  induction n generalizing low with
  | zero => simp [Zrange_aux]
  | succ n ih =>
      rw [Zrange_aux, List.nodup_cons]
      exact ⟨by rw [In_Zrange_aux]; omega, ih (low + 1)⟩

theorem NoDup_Zrange (low high : Int) : (Zrange low high).Nodup :=
  NoDup_Zrange_aux _ _

instance finite_Z_range (low high : Int) : Finite (fun x => low ≤ x ∧ x < high) where
  enum := Zrange low high
  enum_ok := In_Zrange low high
  enum_nodup := NoDup_Zrange low high

noncomputable instance finite_Z_range' (low high : Int) (P : Int -> Prop) :
    Finite (fun x => (low ≤ x ∧ x < high) ∧ P x) where
  enum := (Zrange low high).filter (fun x => @decide (P x) (prop_dec (P x)))
  enum_ok := by
    intro x
    simp only [List.mem_filter, decide_eq_true_eq, ← In_Zrange]
  enum_nodup := NoDup_filter_bool _ _ (NoDup_Zrange low high)

theorem sum_range_unfold (low high : Int) (f : Int -> Int) :
    sum (fun x => low ≤ x ∧ x < high) f =
      (Zrange low high).foldr (fun x acc => f x + acc) 0 := rfl

theorem fold_Zrange_aux_shift (n : Nat) (low : Int) (f : Int -> Int) :
    (Zrange_aux (low + 1) n).foldr (fun x acc => f x + acc) 0 =
    (Zrange_aux low n).foldr (fun x acc => f (x + 1) + acc) 0 := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih => simp only [Zrange_aux, List.foldr_cons, ih]

theorem Zrange_aux_app (n m : Nat) (low : Int) :
    Zrange_aux low (n + m) = Zrange_aux low n ++ Zrange_aux (low + Int.ofNat n) m := by
  induction n generalizing low with
  | zero => simp [Zrange_aux]
  | succ n ih =>
      simp only [Nat.succ_add, Zrange_aux, List.cons_append, ih]
      rw [show low + 1 + Int.ofNat n = low + Int.ofNat (n + 1) by
        simp only [Int.ofNat_eq_coe]; omega]

theorem fold_Zsum_app (l1 l2 : List Int) (f : Int -> Int) :
    (l1 ++ l2).foldr (fun x acc => f x + acc) 0 =
    l1.foldr (fun x acc => f x + acc) 0 + l2.foldr (fun x acc => f x + acc) 0 := by
  induction l1 with
  | nil => simp
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

theorem fold_Zrange_aux_shift_by (n : Nat) (low k : Int) (f : Int -> Int) :
    (Zrange_aux (low + k) n).foldr (fun x acc => f x + acc) 0 =
    (Zrange_aux low n).foldr (fun x acc => f (x + k) + acc) 0 := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih =>
      simp only [Zrange_aux, List.foldr_cons]
      rw [show low + k + 1 = low + 1 + k by omega, ih]

theorem fold_Zsum_ext_in (l : List Int) (f g : Int -> Int)
    (h : ∀ x, x ∈ l -> f x = g x) :
    l.foldr (fun x acc => f x + acc) 0 = l.foldr (fun x acc => g x + acc) 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem In_Zrange_aux_lb (n : Nat) (low x : Int) (h : x ∈ Zrange_aux low n) :
    low ≤ x := ((In_Zrange_aux n low x).mp h).1

theorem sum_Z_range_empty (low high : Int) (f : Int -> Int) (h : high ≤ low) :
    sum (fun x => low ≤ x ∧ x < high) f = 0 := by
  rw [sum_range_unfold, Zrange, show (high - low).toNat = 0 by omega]
  rfl

theorem sum_Z_range_cons (low high : Int) (f : Int -> Int) (h : low < high) :
    sum (fun x => low ≤ x ∧ x < high) f =
    f low + sum (fun x => low + 1 ≤ x ∧ x < high) f := by
  simp only [sum_range_unfold, Zrange]
  rw [show (high - low).toNat = (high - (low + 1)).toNat + 1 by omega]
  rfl

theorem sum_Z_range_shift_1 (low high : Int) (f : Int -> Int) :
    sum (fun x => low + 1 ≤ x ∧ x < high + 1) f =
    sum (fun x => low ≤ x ∧ x < high) (fun x => f (x + 1)) := by
  simp only [sum_range_unfold, Zrange]
  rw [show high + 1 - (low + 1) = high - low by omega]
  exact fold_Zrange_aux_shift _ _ _

theorem sum_Z_range_shift (low high k : Int) (f : Int -> Int) :
    sum (fun x => low + k ≤ x ∧ x < high + k) f =
    sum (fun x => low ≤ x ∧ x < high) (fun x => f (x + k)) := by
  simp only [sum_range_unfold, Zrange]
  rw [show high + k - (low + k) = high - low by omega]
  exact fold_Zrange_aux_shift_by _ _ _ _

theorem sum_Z_range_factor_l (low high c : Int) (f : Int -> Int) :
    sum (fun x => low ≤ x ∧ x < high) (fun x => c * f x) =
    c * sum (fun x => low ≤ x ∧ x < high) f := sum_factor_l _ _ _

theorem sum_Z_range_factor_r (low high c : Int) (f : Int -> Int) :
    sum (fun x => low ≤ x ∧ x < high) (fun x => f x * c) =
    sum (fun x => low ≤ x ∧ x < high) f * c := sum_factor_r _ _ _

theorem sum_Z_range_ext (low high : Int) (f g : Int -> Int)
    (h : ∀ x, (low ≤ x ∧ x < high) -> f x = g x) :
    sum (fun x => low ≤ x ∧ x < high) f = sum (fun x => low ≤ x ∧ x < high) g :=
  sum_ext _ _ _ h

theorem sum_Z_range_zero (low high : Int) :
    sum (fun x => low ≤ x ∧ x < high) (fun _ => 0) = 0 := sum_zero _

theorem sum_Z_range_eq_zero (low high : Int) (f : Int -> Int)
    (h : ∀ x, (low ≤ x ∧ x < high) -> f x = 0) :
    sum (fun x => low ≤ x ∧ x < high) f = 0 :=
  (sum_Z_range_ext low high f (fun _ => 0) h).trans (sum_Z_range_zero low high)

theorem sum_Z_range_single (i : Int) (f : Int -> Int) :
    sum (fun x => i ≤ x ∧ x < i + 1) f = f i := by
  rw [sum_Z_range_cons i (i + 1) f (by omega),
    sum_Z_range_empty (i + 1) (i + 1) f (by omega), Int.add_zero]

theorem sum_Z_range_add (low high : Int) (f g : Int -> Int) :
    sum (fun x => low ≤ x ∧ x < high) (fun x => f x + g x) =
    sum (fun x => low ≤ x ∧ x < high) f + sum (fun x => low ≤ x ∧ x < high) g :=
  sum_add _ _ _

theorem sum_Z_range_sub (low high : Int) (f g : Int -> Int) :
    sum (fun x => low ≤ x ∧ x < high) (fun x => f x - g x) =
    sum (fun x => low ≤ x ∧ x < high) f - sum (fun x => low ≤ x ∧ x < high) g :=
  sum_sub _ _ _

theorem sum_Z_range_le (low high : Int) (f g : Int -> Int)
    (h : ∀ x, (low ≤ x ∧ x < high) -> f x ≤ g x) :
    sum (fun x => low ≤ x ∧ x < high) f ≤ sum (fun x => low ≤ x ∧ x < high) g :=
  sum_le _ _ _ h

theorem sum_Z_range_const (low high c : Int) (h : low ≤ high) :
    sum (fun x => low ≤ x ∧ x < high) (fun _ => c) = (high - low) * c := by
  have hf : ∀ (n : Nat) (start : Int),
      (Zrange_aux start n).foldr (fun _ acc => c + acc) 0 = Int.ofNat n * c := by
    intro n
    induction n with
    | zero => intro start; simp [Zrange_aux]
    | succ n ih =>
        intro start
        simp only [Zrange_aux, List.foldr_cons, ih, Int.ofNat_eq_coe, Int.natCast_add,
          Int.natCast_one, Int.add_mul,
          Int.one_mul]
        omega
  rw [sum_range_unfold, Zrange, hf]
  simp only [Int.ofNat_eq_coe, Int.toNat_of_nonneg (by omega : 0 ≤ high - low)]

theorem sum_Z_range_upper_bound (low high : Int) (f : Int -> Int) (b : Int)
    (h : low ≤ high) (hb : ∀ x, (low ≤ x ∧ x < high) -> f x ≤ b) :
    sum (fun x => low ≤ x ∧ x < high) f ≤ (high - low) * b := by
  rw [← sum_Z_range_const low high b h]
  exact sum_Z_range_le _ _ _ _ hb

theorem sum_Z_range_lower_bound (low high : Int) (f : Int -> Int) (b : Int)
    (h : low ≤ high) (hb : ∀ x, (low ≤ x ∧ x < high) -> b ≤ f x) :
    (high - low) * b ≤ sum (fun x => low ≤ x ∧ x < high) f := by
  rw [← sum_Z_range_const low high b h]
  exact sum_Z_range_le _ _ _ _ hb

theorem sum_Z_range_bounds (low high : Int) (f : Int -> Int) (lb ub : Int)
    (h : low ≤ high) (hb : ∀ x, (low ≤ x ∧ x < high) -> lb ≤ f x ∧ f x ≤ ub) :
    (high - low) * lb ≤ sum (fun x => low ≤ x ∧ x < high) f ∧
    sum (fun x => low ≤ x ∧ x < high) f ≤ (high - low) * ub :=
  ⟨sum_Z_range_lower_bound _ _ _ _ h (fun x hx => (hb x hx).1),
    sum_Z_range_upper_bound _ _ _ _ h (fun x hx => (hb x hx).2)⟩

theorem sum_Z_range_split (low mid high : Int) (f : Int -> Int)
    (h : low ≤ mid ∧ mid ≤ high) :
    sum (fun x => low ≤ x ∧ x < high) f =
    sum (fun x => low ≤ x ∧ x < mid) f + sum (fun x => mid ≤ x ∧ x < high) f := by
  simp only [sum_range_unfold, Zrange]
  rw [show (high - low).toNat = (mid - low).toNat + (high - mid).toNat by omega,
    Zrange_aux_app, fold_Zsum_app,
    show low + Int.ofNat (mid - low).toNat = mid by
      simp only [Int.ofNat_eq_coe]; omega]

theorem sum_Z_range_extend_right (low high : Int) (f : Int -> Int) (h : low ≤ high) :
    sum (fun x => low ≤ x ∧ x < high + 1) f =
    sum (fun x => low ≤ x ∧ x < high) f + f high := by
  rw [sum_Z_range_split low high (high + 1) f (by omega), sum_Z_range_single]

theorem sum_Z_range_extend_left (low high : Int) (f : Int -> Int) (h : low ≤ high) :
    sum (fun x => low - 1 ≤ x ∧ x < high) f =
    f (low - 1) + sum (fun x => low ≤ x ∧ x < high) f := by
  rw [sum_Z_range_cons (low - 1) high f (by omega)]
  rw [show low - 1 + 1 = low by omega]

theorem Znth_In_Zlength {A : Type u} (l : List A) (default : A) (i : Int)
    (hi : 0 ≤ i ∧ i < Zlength l) : Znth i l default ∈ l := by
  have hn : i.toNat < l.length := by
    simp only [Zlength, Int.ofNat_eq_coe] at hi
    omega
  simp [Znth, List.getD, hn, List.getElem_mem]

theorem Forall_Znth_Zlength {A : Type u} (P : A -> Prop) (l : List A)
    (default : A) (i : Int) (hp : AUXLib.Forall P l) (hi : 0 ≤ i ∧ i < Zlength l) :
    P (Znth i l default) := hp.mem (Znth_In_Zlength l default i hi)

theorem sum_Z_range_Znth_cons_indexed {A : Type u} (default a : A) (l : List A)
    (F : Int -> A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (a :: l)) (fun i => F i (Znth i (a :: l) default)) =
    F 0 a + sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => F (i + 1) (Znth i l default)) := by
  rw [Zlength_cons, sum_Z_range_cons 0 (Zlength l + 1) _ (by have := Zlength_nonneg l; omega)]
  simp only [Znth0_cons]
  congr 1
  rw [sum_Z_range_shift_1 0 (Zlength l)]
  apply sum_Z_range_ext
  intro i hi
  rw [Znth_cons default (i + 1) a l (by omega)]
  rw [show i + 1 - 1 = i by omega]

theorem sum_Z_range_Znth_cons {A : Type u} (default a : A) (l : List A) (f : A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (a :: l)) (fun i => f (Znth i (a :: l) default)) =
    f a + sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => f (Znth i l default)) :=
  sum_Z_range_Znth_cons_indexed default a l (fun _ x => f x)

theorem sum_Z_range_Znth_app_indexed {A : Type u} (default : A) (l1 l2 : List A)
    (F : Int -> A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (l1 ++ l2)) (fun i => F i (Znth i (l1 ++ l2) default)) =
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l1) (fun i => F i (Znth i l1 default)) +
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l2) (fun i => F (i + Zlength l1) (Znth i l2 default)) := by
  have h1 := Zlength_nonneg l1
  have h2 := Zlength_nonneg l2
  rw [Zlength_app, sum_Z_range_split 0 (Zlength l1) _ _ (by omega)]
  congr 1
  · apply sum_Z_range_ext
    intro i hi
    have hz : Znth i (l1 ++ l2) default = Znth i l1 default :=
      ListLib.app_Znth1 default l1 l2 i hi
    rw [hz]
  · have hs := sum_Z_range_shift 0 (Zlength l2) (Zlength l1)
      (fun i => F i (Znth i (l1 ++ l2) default))
    rw [show (0 : Int) + Zlength l1 = Zlength l1 by omega] at hs
    rw [show Zlength l2 + Zlength l1 = Zlength l1 + Zlength l2 by omega] at hs
    rw [hs]
    apply sum_Z_range_ext
    intro i hi
    rw [app_Znth2 default l1 l2 (i + Zlength l1) (by omega)]
    rw [show i + Zlength l1 - Zlength l1 = i by omega]

theorem sum_Z_range_Znth_app {A : Type u} (default : A) (l1 l2 : List A) (f : A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (l1 ++ l2)) (fun i => f (Znth i (l1 ++ l2) default)) =
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l1) (fun i => f (Znth i l1 default)) +
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l2) (fun i => f (Znth i l2 default)) :=
  sum_Z_range_Znth_app_indexed default l1 l2 (fun _ x => f x)

theorem sum_Z_range_Znth_app_single_indexed {A : Type u} (default x : A) (l : List A)
    (F : Int -> A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (l ++ [x])) (fun i => F i (Znth i (l ++ [x]) default)) =
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => F i (Znth i l default)) + F (Zlength l) x := by
  rw [sum_Z_range_Znth_app_indexed default l [x] F, Zlength_cons, Zlength_nil,
    sum_Z_range_single]
  simp only [Znth0_cons, Int.zero_add]

theorem sum_Z_range_Znth_app_single {A : Type u} (default x : A) (l : List A) (f : A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (l ++ [x])) (fun i => f (Znth i (l ++ [x]) default)) =
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => f (Znth i l default)) + f x :=
  sum_Z_range_Znth_app_single_indexed default x l (fun _ y => f y)

theorem sum_Z_range_Znth_repeat_indexed {A : Type u} (default x : A) (n : Nat)
    (F : Int -> A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (AUXLib.«repeat» x n))
      (fun i => F i (Znth i (AUXLib.«repeat» x n) default)) =
    sum (fun i : Int => 0 ≤ i ∧ i < Int.ofNat n) (fun i => F i x) := by
  have hl : Zlength (AUXLib.«repeat» x n) = Int.ofNat n := by
    simp [Zlength, AUXLib.«repeat»]
  rw [hl]
  apply sum_Z_range_ext
  intro i hi
  rw [Znth_repeat_lt default n i x hi]

theorem sum_Z_range_Znth_repeat {A : Type u} (default x : A) (n : Nat) (f : A -> Int) :
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength (AUXLib.«repeat» x n))
      (fun i => f (Znth i (AUXLib.«repeat» x n) default)) = Int.ofNat n * f x := by
  rw [sum_Z_range_Znth_repeat_indexed default x n (fun _ y => f y),
    sum_Z_range_const 0 (Int.ofNat n) (f x) (Int.ofNat_zero_le n)]
  simp only [Int.sub_zero]

theorem list_sum_as_Z_range_sum (l : List Int) :
    AUXLib.sum l = sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => Znth i l 0) := by
  induction l with
  | nil => rw [Zlength_nil, sum_Z_range_empty 0 0 _ (by omega)]; rfl
  | cons a l ih =>
      have hc := sum_Z_range_Znth_cons 0 a l id
      change sum (fun i : Int => 0 ≤ i ∧ i < Zlength (a :: l)) (fun i => Znth i (a :: l) 0) =
        a + sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => Znth i l 0) at hc
      rw [hc]
      change a + AUXLib.sum l = a + sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => Znth i l 0)
      rw [ih]

theorem list_sum_sublist_as_Z_range_sum (l : List Int) (lo hi : Int)
    (hl : 0 ≤ lo ∧ lo ≤ hi) (hh : hi ≤ Zlength l) :
    AUXLib.sum (sublist lo hi l) = sum (fun i => lo ≤ i ∧ i < hi) (fun i => Znth i l 0) := by
  have hlen : Zlength (sublist lo hi l) = hi - lo := ListLib.Zlength_sublist lo hi l hl hh
  rw [list_sum_as_Z_range_sum, hlen]
  calc
    _ = sum (fun i : Int => 0 ≤ i ∧ i < hi - lo) (fun i => Znth (i + lo) l 0) := by
      apply sum_Z_range_ext
      intro i hi'
      exact Znth_sublist 0 lo i hi l hl.1 hi'
    _ = _ := by
      have hs := sum_Z_range_shift 0 (hi - lo) lo (fun i => Znth i l 0)
      rw [show (0 : Int) + lo = lo by omega, show hi - lo + lo = hi by omega] at hs
      exact hs.symm

theorem list_sum_map_as_Z_range_sum {A : Type u} (default : A) (f : A -> Int) (l : List A) :
    AUXLib.sum (l.map f) =
    sum (fun i : Int => 0 ≤ i ∧ i < Zlength l) (fun i => f (Znth i l default)) := by
  induction l with
  | nil => rw [Zlength_nil, sum_Z_range_empty 0 0 _ (by omega)]; rfl
  | cons a l ih =>
      rw [sum_Z_range_Znth_cons default a l f]
      change f a + AUXLib.sum (l.map f) = _
      rw [ih]

theorem list_sum_map_combine_as_Z_range_sum {A : Type u} {B : Type v}
    (default_a : A) (default_b : B) (f : A -> B -> Int) (l1 : List A) (l2 : List B) :
    AUXLib.sum ((l1.zip l2).map (fun p => f p.1 p.2)) =
    sum (fun i : Int => 0 ≤ i ∧ i < min (Zlength l1) (Zlength l2))
      (fun i => f (Znth i l1 default_a) (Znth i l2 default_b)) := by
  induction l1 generalizing l2 with
  | nil =>
      simp only [List.zip_nil_left, List.map_nil, Zlength_nil]
      rw [Int.min_eq_left (Zlength_nonneg l2), sum_Z_range_empty 0 0 _ (by omega)]
      rfl
  | cons a l1 ih =>
      cases l2 with
      | nil =>
          simp only [List.zip_nil_right, List.map_nil, Zlength_nil]
          rw [Int.min_eq_right (Zlength_nonneg (a :: l1)), sum_Z_range_empty 0 0 _ (by omega)]
          rfl
      | cons b l2 =>
          change f a b + AUXLib.sum ((l1.zip l2).map (fun p => f p.1 p.2)) = _
          rw [ih, Zlength_cons, Zlength_cons]
          have hm : min (Zlength l1 + 1) (Zlength l2 + 1) = min (Zlength l1) (Zlength l2) + 1 := by
            omega
          have hn : 0 ≤ min (Zlength l1) (Zlength l2) := by
            have := Zlength_nonneg l1
            have := Zlength_nonneg l2
            omega
          rw [hm, sum_Z_range_cons 0 (min (Zlength l1) (Zlength l2) + 1) _ (by omega)]
          simp only [Znth0_cons]
          congr 1
          rw [sum_Z_range_shift_1 0 (min (Zlength l1) (Zlength l2))]
          apply sum_Z_range_ext
          intro i hi
          rw [Znth_cons default_a (i + 1) a l1 (by omega),
            Znth_cons default_b (i + 1) b l2 (by omega)]
          rw [show i + 1 - 1 = i by omega]

end SumLib
