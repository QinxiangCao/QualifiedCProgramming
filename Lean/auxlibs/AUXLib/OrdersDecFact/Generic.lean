import AUXLib.Compatibility.OrdersTac
import AUXLib.Compatibility.Specif

/-! Generic application of the AUXLib.OrdersDecFact functor to a lawful order.
The older typeclass facade remains available without changing its clients. -/

namespace AUXLib.CoqOrders.OrderedTypeFullDecFacts

open OrderedTypeFullFacts
universe u

abbrev Decision (O : OrderedTypeFull.{u}) (x y : O.t) : Type :=
  sumor (Sumbool (O.lt x y) (O.lt y x)) (O.eq x y)

variable (O : OrderedTypeFull.{u})

local instance : LT O.t := ⟨O.lt⟩
local instance : LE O.t := ⟨O.le⟩
local instance : DecidableSetoid O.t := O.toDecidableSetoid

def dec (x y : O.t) : Decision O x y :=
  match hc : O.compare x y with
  | .eq => .inright ((compare_eq_iff O x y).mp hc)
  | .lt => .inleft (.left ((compare_lt_iff O x y).mp hc))
  | .gt => .inleft (.right ((compare_gt_iff O x y).mp hc))

def lt_dec (x y : O.t) : Decidable (O.lt x y) :=
  match dec O x y with
  | .inleft (.left h) => .isTrue h
  | .inleft (.right h) => .isFalse (fun h' => lt_asymm O x y h' h)
  | .inright h => .isFalse (fun h' => lt_not_eq O x y h' h)

def le_dec (x y : O.t) : Decidable (O.le x y) :=
  match dec O x y with
  | .inleft (.left h) => .isTrue ((O.le_lteq x y).mpr (Or.inl h))
  | .inleft (.right h) => .isFalse (fun h' => (le_not_gt_iff O x y).mp h' h)
  | .inright h => .isTrue ((O.le_lteq x y).mpr (Or.inr h))

def gt_dec (x y : O.t) : Decidable (O.lt y x) :=
  match dec O x y with
  | .inleft (.left h) => .isFalse (fun h' => lt_asymm O x y h h')
  | .inleft (.right h) => .isTrue h
  | .inright h => .isFalse (fun h' => lt_not_eq O y x h' (eq_sym O x y h))

def ge_dec (x y : O.t) : Decidable (O.le y x) :=
  match dec O x y with
  | .inleft (.left h) => .isFalse (fun h' => (le_not_gt_iff O y x).mp h' h)
  | .inleft (.right h) => .isTrue ((O.le_lteq y x).mpr (Or.inl h))
  | .inright h => .isTrue ((O.le_lteq y x).mpr (Or.inr (eq_sym O x y h)))

def lt_ge_dec (x y : O.t) : Sumbool (O.lt x y) (O.le y x) :=
  match dec O x y with
  | .inleft (.left h) => .left h
  | .inleft (.right h) => .right ((O.le_lteq y x).mpr (Or.inl h))
  | .inright h => .right ((O.le_lteq y x).mpr (Or.inr (eq_sym O x y h)))

def lt_le_dec (x y : O.t) : Sumbool (O.lt x y) (O.le y x) :=
  match dec O x y with
  | .inleft (.left h) => .left h
  | .inleft (.right h) => .right ((O.le_lteq y x).mpr (Or.inl h))
  | .inright h => .right ((O.le_lteq y x).mpr (Or.inr (eq_sym O x y h)))

def le_gt_dec (x y : O.t) : Sumbool (O.le x y) (O.lt y x) :=
  match dec O x y with
  | .inleft (.left h) => .left ((O.le_lteq x y).mpr (Or.inl h))
  | .inleft (.right h) => .right h
  | .inright h => .left ((O.le_lteq x y).mpr (Or.inr h))

def gt_le_dec (x y : O.t) : Sumbool (O.lt y x) (O.le x y) :=
  match dec O x y with
  | .inleft (.left h) => .right ((O.le_lteq x y).mpr (Or.inl h))
  | .inleft (.right h) => .left h
  | .inright h => .right ((O.le_lteq x y).mpr (Or.inr h))

def ge_lt_dec (x y : O.t) : Sumbool (O.le y x) (O.lt x y) :=
  match dec O x y with
  | .inleft (.left h) => .right h
  | .inleft (.right h) => .left ((O.le_lteq y x).mpr (Or.inl h))
  | .inright h => .left ((O.le_lteq y x).mpr (Or.inr (eq_sym O x y h)))

def toDecision : @OrderedTypeFullDecision O.t ⟨O.lt⟩ ⟨O.le⟩ O.toDecidableSetoid where
  dec x y := match dec O x y with
    | .inleft (.left h) => .lt h
    | .inleft (.right h) => .gt h
    | .inright h => .eq h
  ltDec := lt_dec O
  leDec := le_dec O
  gtDec := gt_dec O
  geDec := ge_dec O
  ltGeDec := lt_ge_dec O
  ltLeDec := lt_le_dec O
  leGtDec := le_gt_dec O
  gtLeDec := gt_le_dec O
  geLtDec := ge_lt_dec O

end AUXLib.CoqOrders.OrderedTypeFullDecFacts
