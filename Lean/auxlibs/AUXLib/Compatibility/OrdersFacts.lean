import AUXLib.Compatibility.Orders
import Lean

/-! Coq Structures.OrdersFacts: CompareFacts and OrderedTypeFullFacts.
Other functors in that source file are outside this dependency slice. -/

namespace AUXLib.CoqOrders.OrderedTypeFullFacts

universe u
variable (O : OrderedTypeFull.{u})

theorem eq_refl (x : O.t) : O.eq x x := O.eq_equiv.refl x
theorem eq_sym (x y : O.t) : O.eq x y → O.eq y x := O.eq_equiv.symm x y
theorem eq_trans (x y z : O.t) : O.eq x y → O.eq y z → O.eq x z := O.eq_equiv.trans x y z
theorem lt_irrefl (x : O.t) : ¬O.lt x x := O.lt_strorder.irrefl x
theorem lt_trans (x y z : O.t) : O.lt x y → O.lt y z → O.lt x z := O.lt_strorder.trans x y z

theorem lt_eq (x y z : O.t) (h : O.lt x y) (e : O.eq y z) : O.lt x z :=
  (O.lt_compat.proper x x (eq_refl O x) y z e).mp h

theorem eq_lt (x y z : O.t) (e : O.eq x y) (h : O.lt y z) : O.lt x z :=
  (O.lt_compat.proper x y e z z (eq_refl O z)).mpr h

theorem lt_not_eq (x y : O.t) (h : O.lt x y) (e : O.eq x y) : False :=
  lt_irrefl O x (lt_eq O x y x h (eq_sym O x y e))

theorem lt_asymm (x y : O.t) (h : O.lt x y) (h' : O.lt y x) : False :=
  lt_irrefl O x (lt_trans O x y x h h')

theorem lt_total (x y : O.t) : O.lt x y ∨ O.eq x y ∨ O.lt y x := by
  have hs := O.compare_spec x y
  generalize O.compare x y = c at hs
  cases hs with
  | CompEq h => exact Or.inr (Or.inl h)
  | CompLt h => exact Or.inl h
  | CompGt h => exact Or.inr (Or.inr h)

theorem compare_eq_iff (x y : O.t) : O.compare x y = .eq ↔ O.eq x y := by
  have hs := O.compare_spec x y
  generalize O.compare x y = c at hs ⊢
  cases hs with
  | CompEq h => exact ⟨fun _ => h, fun _ => rfl⟩
  | CompLt h => exact ⟨(fun h => nomatch h), fun e => (lt_not_eq O x y h e).elim⟩
  | CompGt h => exact ⟨(fun h => nomatch h), fun e => (lt_not_eq O y x h (eq_sym O x y e)).elim⟩

theorem compare_eq {x y : O.t} : O.compare x y = .eq → O.eq x y := (compare_eq_iff O x y).mp

theorem compare_lt_iff (x y : O.t) : O.compare x y = .lt ↔ O.lt x y := by
  have hs := O.compare_spec x y
  generalize O.compare x y = c at hs ⊢
  cases hs with
  | CompEq e => exact ⟨(fun h => nomatch h), fun h => (lt_not_eq O x y h e).elim⟩
  | CompLt h => exact ⟨fun _ => h, fun _ => rfl⟩
  | CompGt h => exact ⟨(fun h => nomatch h), fun h' => (lt_asymm O x y h' h).elim⟩

theorem compare_gt_iff (x y : O.t) : O.compare x y = .gt ↔ O.lt y x := by
  have hs := O.compare_spec x y
  generalize O.compare x y = c at hs ⊢
  cases hs with
  | CompEq e => exact ⟨(fun h => nomatch h), fun h => (lt_not_eq O y x h (eq_sym O x y e)).elim⟩
  | CompLt h => exact ⟨(fun h => nomatch h), fun h' => (lt_asymm O x y h h').elim⟩
  | CompGt h => exact ⟨fun _ => h, fun _ => rfl⟩

theorem compare_nlt_iff (x y : O.t) : O.compare x y ≠ .lt ↔ ¬O.lt x y :=
  not_congr (compare_lt_iff O x y)

theorem compare_ngt_iff (x y : O.t) : O.compare x y ≠ .gt ↔ ¬O.lt y x :=
  not_congr (compare_gt_iff O x y)

instance compare_compat : Proper (O.eq ==> O.eq ==> _root_.Eq) O.compare where
  proper x x' hx y y' hy := by
    cases hc : O.compare x' y' with
    | eq =>
      exact (compare_eq_iff O x y).mpr
        (eq_trans O x x' y hx (eq_trans O x' y' y
          ((compare_eq_iff O x' y').mp hc) (eq_sym O y y' hy)))
    | lt =>
      exact (compare_lt_iff O x y).mpr
        ((O.lt_compat.proper x x' hx y y' hy).mpr ((compare_lt_iff O x' y').mp hc))
    | gt =>
      exact (compare_gt_iff O x y).mpr
        ((O.lt_compat.proper y y' hy x x' hx).mpr ((compare_gt_iff O x' y').mp hc))

theorem compare_refl (x : O.t) : O.compare x x = .eq := (compare_eq_iff O x x).mpr (eq_refl O x)

theorem compare_antisym (x y : O.t) : O.compare y x = CompOpp (O.compare x y) := by
  cases hc : O.compare x y with
  | eq => exact (compare_eq_iff O y x).mpr (eq_sym O x y ((compare_eq_iff O x y).mp hc))
  | lt => exact (compare_gt_iff O y x).mpr ((compare_lt_iff O x y).mp hc)
  | gt => exact (compare_lt_iff O y x).mpr ((compare_gt_iff O x y).mp hc)

theorem le_refl (x : O.t) : O.le x x := (O.le_lteq x x).mpr (Or.inr (eq_refl O x))

theorem le_trans (x y z : O.t) (h : O.le x y) (h' : O.le y z) : O.le x z := by
  rcases (O.le_lteq x y).mp h with h | h <;> rcases (O.le_lteq y z).mp h' with h' | h'
  · exact (O.le_lteq x z).mpr (Or.inl (lt_trans O x y z h h'))
  · exact (O.le_lteq x z).mpr (Or.inl (lt_eq O x y z h h'))
  · exact (O.le_lteq x z).mpr (Or.inl (eq_lt O x y z h h'))
  · exact (O.le_lteq x z).mpr (Or.inr (eq_trans O x y z h h'))

theorem le_lt_trans (x y z : O.t) (h : O.le x y) (h' : O.lt y z) : O.lt x z := by
  rcases (O.le_lteq x y).mp h with h | h
  · exact lt_trans O x y z h h'
  · exact eq_lt O x y z h h'

theorem lt_le_trans (x y z : O.t) (h : O.lt x y) (h' : O.le y z) : O.lt x z := by
  rcases (O.le_lteq y z).mp h' with h' | h'
  · exact lt_trans O x y z h h'
  · exact lt_eq O x y z h h'

instance le_compat : Proper (O.eq ==> O.eq ==> Iff) O.le where
  proper x x' hx y y' hy := by
    rw [O.le_lteq, O.le_lteq]
    apply or_congr (O.lt_compat.proper x x' hx y y' hy)
    exact ⟨fun h => eq_trans O x' x y' (eq_sym O x x' hx) (eq_trans O x y y' h hy),
      fun h => eq_trans O x x' y hx (eq_trans O x' y' y h (eq_sym O y y' hy))⟩

instance le_preorder : PreOrder O.le := ⟨le_refl O, le_trans O⟩

theorem eq_is_le_ge (x y : O.t) : O.eq x y ↔ O.le x y ∧ O.le y x := by
  constructor
  · intro h
    exact ⟨(O.le_lteq x y).mpr (Or.inr h), (O.le_lteq y x).mpr (Or.inr (eq_sym O x y h))⟩
  · rintro ⟨h, h'⟩
    rcases (O.le_lteq x y).mp h with h | h
    · rcases (O.le_lteq y x).mp h' with h' | h'
      · exact (lt_asymm O x y h h').elim
      · exact eq_sym O y x h'
    · exact h

instance le_order : PartialOrder O.eq O.le := ⟨eq_is_le_ge O⟩
instance le_antisym : Antisymmetric O.t O.eq O.le := ⟨fun {x y} h h' => (eq_is_le_ge O x y).mpr ⟨h, h'⟩⟩

theorem le_not_gt_iff (x y : O.t) : O.le x y ↔ ¬O.lt y x := by
  constructor
  · intro h h'
    rcases (O.le_lteq x y).mp h with h | h
    · exact lt_asymm O x y h h'
    · exact lt_not_eq O y x h' (eq_sym O x y h)
  · intro hn
    rcases lt_total O x y with h | h | h
    · exact (O.le_lteq x y).mpr (Or.inl h)
    · exact (O.le_lteq x y).mpr (Or.inr h)
    · exact (hn h).elim

theorem lt_not_ge_iff (x y : O.t) : O.lt x y ↔ ¬O.le y x := by
  constructor
  · intro h h'
    exact (le_not_gt_iff O y x).mp h' h
  · intro hn
    rcases lt_total O x y with h | h | h
    · exact h
    · exact (hn ((O.le_lteq y x).mpr (Or.inr (eq_sym O x y h)))).elim
    · exact (hn ((O.le_lteq y x).mpr (Or.inl h))).elim

theorem le_or_gt (x y : O.t) : O.le x y ∨ O.lt y x := by
  rcases lt_total O x y with h | h | h
  · exact Or.inl ((O.le_lteq x y).mpr (Or.inl h))
  · exact Or.inl ((O.le_lteq x y).mpr (Or.inr h))
  · exact Or.inr h

theorem lt_or_ge (x y : O.t) : O.lt x y ∨ O.le y x := by
  rcases le_or_gt O y x with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem compare_le_iff (x y : O.t) : O.compare x y ≠ .gt ↔ O.le x y :=
  (compare_ngt_iff O x y).trans (le_not_gt_iff O x y).symm

theorem compare_ge_iff (x y : O.t) : O.compare x y ≠ .lt ↔ O.le y x :=
  (compare_nlt_iff O x y).trans (le_not_gt_iff O y x).symm

end AUXLib.CoqOrders.OrderedTypeFullFacts
