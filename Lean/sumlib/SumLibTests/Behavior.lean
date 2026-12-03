import SumLib

namespace SumLibTests

open AUXLib.CoqList

example : nodup (inferInstance : DecidableEq Int) [1, 2, 1, 3, 2] = [1, 3, 2] := by decide
example : nodup (inferInstance : DecidableEq Int) [1, 2, 1] ≠ ([1, 2, 1] : List Int).eraseDups := by decide
example : remove (inferInstance : DecidableEq Int) 1 [1, 2, 1, 3] = [2, 3] := by decide
example : remove (inferInstance : DecidableEq Int) 4 [1, 2, 1] = [1, 2, 1] := by decide
example : nodup (inferInstance : DecidableEq Int) [] = [] := rfl

example : SumLib.Zrange (-2) 3 = [-2, -1, 0, 1, 2] := by decide
example : SumLib.Zrange 3 3 = [] := by decide
example : SumLib.Zrange 3 (-2) = [] := by decide
example : SumLib.Zrange_aux (-4) 0 = [] := rfl
example : SumLib.sum (fun i : Int => -2 ≤ i ∧ i < 3) (fun i => i * i) = 10 := by decide
example : SumLib.sum (fun i : Int => 3 ≤ i ∧ i < -2) (fun _ => -7) = 0 := by decide
example : SumLib.sum (fun i : Int => 0 ≤ i ∧ i < 3) (fun _ => -2) = -6 := by decide
example : SumLib.sum (fun i : Int => 4 ≤ i ∧ i < 5) (fun i => i * i) = 16 := by decide

example : SumLib.Zrect 0 2 (-1) 1 = [(0, -1), (0, 0), (1, -1), (1, 0)] := by decide
example : SumLib.Zrect 2 0 (-1) 1 = [] := by decide
example : SumLib.Zrect 0 2 1 (-1) = [] := by decide
example : SumLib.sum (fun p : Int × Int => (0 ≤ p.1 ∧ p.1 < 2) ∧ (-1 ≤ p.2 ∧ p.2 < 1))
    (fun p => 10 * p.1 + p.2) = 18 := by decide
example : SumLib.sum (fun x : Int => 0 ≤ x ∧ x < 2)
    (fun x => SumLib.sum (fun y : Int => -1 ≤ y ∧ y < 1) (fun y => 10 * x + y)) = 18 := by decide

example : (SumLib.finite_list_member (inferInstance : DecidableEq Int) [1, 2, 1]).enum = [2, 1] := by decide
example : @SumLib.sum Int (fun x => x ∈ [1, 2, 1])
    (SumLib.finite_list_member inferInstance [1, 2, 1]) id = 3 := by decide
example : AUXLib.sum [1, 2, 1] = 4 := by decide
example : @SumLib.sum Int (fun x => x ∈ []) (SumLib.finite_list_member inferInstance []) id = 0 := by decide

-- Freeze selected instance bodies as well as membership: enum order is observable.
example (lo hi : Int) :
    (inferInstance : SumLib.Finite (fun x => lo ≤ x ∧ x < hi)).enum =
      SumLib.Zrange lo hi := rfl
example (lo hi : Int) (P : Int -> Prop) :
    (inferInstance : SumLib.Finite (fun x => (lo ≤ x ∧ x < hi) ∧ P x)).enum =
      (SumLib.Zrange lo hi).filter (fun x => @decide (P x) (SumLib.prop_dec (P x))) := rfl
example (xl xh yl yh : Int) :
    (inferInstance : SumLib.Finite (fun p : Int × Int =>
      (xl ≤ p.1 ∧ p.1 < xh) ∧ (yl ≤ p.2 ∧ p.2 < yh))).enum =
      SumLib.Zrect xl xh yl yh := rfl
example (xl xh yl yh : Int) (P : Int × Int -> Prop) :
    (inferInstance : SumLib.Finite (fun p : Int × Int =>
      (xl ≤ p.1 ∧ p.1 < xh) ∧ (yl ≤ p.2 ∧ p.2 < yh) ∧ P p)).enum =
      (SumLib.Zrect xl xh yl yh).filter (fun p => @decide (P p) (SumLib.prop_dec (P p))) := rfl
example {A : Type} (eq_dec : DecidableEq A) (l : List A) :
    (SumLib.finite_list_member eq_dec l).enum = nodup eq_dec l := rfl
example {A : Type} (eq_dec : DecidableEq A) (l : List A) (P : A -> Prop) :
    (SumLib.finite_list_member' eq_dec l P).enum =
      (nodup eq_dec l).filter (fun x => @decide (P x) (SumLib.prop_dec (P x))) := rfl

-- Classical filtering is noncomputable, but its exact result can still be proved.
example (lo hi : Int) :
    (SumLib.finite_Z_range' lo hi (fun _ => True)).enum = SumLib.Zrange lo hi := by
  simp [SumLib.finite_Z_range']
example (l : List Int) :
    (SumLib.finite_list_member' inferInstance l (fun _ => True)).enum =
      nodup (inferInstance : DecidableEq Int) l := by
  simp [SumLib.finite_list_member']
example (l : List Int) :
    (SumLib.finite_list_member' inferInstance l (fun _ => False)).enum = [] := by
  simp [SumLib.finite_list_member']
example (xl xh yl yh : Int) :
    (SumLib.finite_Z_rect' xl xh yl yh (fun _ => True)).enum = SumLib.Zrect xl xh yl yh := by
  simp [SumLib.finite_Z_rect']
example (xl xh yl yh : Int) :
    (SumLib.finite_Z_rect' xl xh yl yh (fun _ => False)).enum = [] := by
  simp [SumLib.finite_Z_rect']
example : (SumLib.finite_Z_range' (-2) 3 (fun x => x ≠ 0)).enum = [-2, -1, 1, 2] := by
  simp [SumLib.finite_Z_range', SumLib.Zrange, SumLib.Zrange_aux]
example : (SumLib.finite_list_member' (inferInstance : DecidableEq Int)
    [1, 2, 1, 3, 2] (fun x => x ≠ 3)).enum = [1, 2] := by
  simp [SumLib.finite_list_member', nodup]
example : (SumLib.finite_Z_rect' 0 2 (-1) 2 (fun p => p.1 + p.2 = 1)).enum =
    [(0, 1), (1, 0)] := by
  simp [SumLib.finite_Z_rect', SumLib.Zrect, SumLib.Zrange, SumLib.Zrange_aux]

example : SumLib.sum (fun x : Int => (-2 ≤ x ∧ x < 3) ∧ x ≠ 0) (fun x => x * x) = 10 := by
  simp [SumLib.sum, SumLib.enum, SumLib.finite_Z_range', SumLib.Zrange, SumLib.Zrange_aux]
example : @SumLib.sum Int (fun x => x ∈ [1, 2, 1, 3, 2] ∧ x ≠ 3)
    (SumLib.finite_list_member' inferInstance [1, 2, 1, 3, 2] (fun x => x ≠ 3)) id = 3 := by
  simp [SumLib.sum, SumLib.enum, SumLib.finite_list_member', nodup]
example : SumLib.sum (fun p : Int × Int => (0 ≤ p.1 ∧ p.1 < 2) ∧
    (-1 ≤ p.2 ∧ p.2 < 2) ∧ p.1 + p.2 = 1) (fun p => 10 * p.1 + p.2) = 11 := by
  simp [SumLib.sum, SumLib.enum, SumLib.finite_Z_rect', SumLib.Zrect, SumLib.Zrange, SumLib.Zrange_aux]

example (lo hi x : Int) (P : Int -> Prop) :
    x ∈ (SumLib.finite_Z_range' lo hi P).enum ↔ (lo ≤ x ∧ x < hi) ∧ P x :=
  ((SumLib.finite_Z_range' lo hi P).enum_ok x).symm
example (lo hi : Int) :
    (SumLib.finite_Z_range' lo hi (fun _ => False)).enum = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  exact ((SumLib.finite_Z_range' lo hi (fun _ => False)).enum_ok x).mpr hx |>.2
example (l : List Int) (P : Int -> Prop) (x : Int) :
    x ∈ (SumLib.finite_list_member' inferInstance l P).enum ↔ x ∈ l ∧ P x :=
  ((SumLib.finite_list_member' inferInstance l P).enum_ok x).symm
example (P : Int × Int -> Prop) (p : Int × Int) :
    p ∈ (SumLib.finite_Z_rect' 0 2 0 3 P).enum ↔
      (0 ≤ p.1 ∧ p.1 < 2) ∧ (0 ≤ p.2 ∧ p.2 < 3) ∧ P p :=
  ((SumLib.finite_Z_rect' 0 2 0 3 P).enum_ok p).symm

-- All arithmetic is over mathematical integers, with source truncation/boundary behavior.
example : AUXLib.Znth (-3) [11, 22] 99 = 11 := by decide
example : AUXLib.Znth 4 [11, 22] 99 = 99 := by decide
example : SumLib.sum (fun i : Int => 0 ≤ i ∧ i < AUXLib.Zlength ([4, 4, 4] : List Int))
    (fun i => AUXLib.Znth i [4, 4, 4] 99) = 12 := by decide
example : AUXLib.sum (AUXLib.sublist 1 3 [10, 20, 30, 40]) = 50 := by decide
example : AUXLib.sum ((([2, 3, 100] : List Int).zip [5, 7]).map (fun p => p.1 * p.2)) = 31 := by decide
example : AUXLib.sum ((([2, 3] : List Int).zip [5, 7, 100]).map (fun p => p.1 * p.2)) = 31 := by decide
example : SumLib.sum (fun i : Int => 0 ≤ i ∧ i < min (AUXLib.Zlength ([2, 3, 100] : List Int))
    (AUXLib.Zlength ([5, 7] : List Int)))
    (fun i => AUXLib.Znth i [2, 3, 100] 99 * AUXLib.Znth i [5, 7] 99) = 31 := by decide

-- Finite is data, not a proof-only finiteness class; the selected enumeration remains observable.
private def reverseEnum : SumLib.Finite (fun x : Int => x = 0 ∨ x = 1) where
  enum := [1, 0]
  enum_ok := by intro x; simp [or_comm]
  enum_nodup := by decide

example : @SumLib.sum Int (fun x => x = 0 ∨ x = 1) reverseEnum (fun x => x + 3) = 7 := by decide
example : reverseEnum.enum = [1, 0] := rfl

end SumLibTests
