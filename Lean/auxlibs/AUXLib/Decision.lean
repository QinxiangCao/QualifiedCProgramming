import AUXLib.Compatibility.List
import AUXLib.Compatibility.Specif
import Lean.Elab.Match

namespace AUXLib

-- Rocq's one-field class is definitionally its proof-carrying sum.
attribute [class] Sumbool
abbrev Decision (P : Prop) := Sumbool P (¬ P)

-- Existing equality procedures return native Decidable. These head-only
-- coercions translate constructors once, without chaining in a cycle.
instance {P : Prop} : CoeHead (Decidable P) (Decision P) where
  coe d := match d with | .isTrue h => .left h | .isFalse h => .right h

instance {P : Prop} : CoeHead (Decision P) (Decidable P) where
  coe d := match d with | .left h => .isTrue h | .right h => .isFalse h

-- Ordinary if selects a branch by its constructor even when both P and Q hold.
instance {P Q : Prop} : CoeSort (Sumbool P Q) Prop where
  coe s := (match s with | .left _ => true | .right _ => false) = true

protected def decide (P : Prop) [d : Decision P] : Sumbool P (¬ P) := d

-- Rocq's two-branch if admits any inductive with two constructors. Retain
-- its branch evidence for the holes opened by refine, including nested casts.
open Lean Elab Term Meta in
local elab "decision_if% " s:term:max " then " yes:term " else " no:term : term <= expected => do
  let e ← elabTerm s none
  let ty ← whnf (← inferType e)
  let some name := ty.getAppFn.constName? | throwError "expected a two-constructor inductive"
  let .inductInfo info ← getConstInfo name | throwError "expected an inductive type"
  let [first, second] := info.ctors | throwError "expected two constructors"
  let reverse := [``Bool, ``Option, ``Decidable].contains name
  let (left, right) := if reverse then (second, first) else (first, second)
  let discr ← exprToSyntax e
  let inputTy ← exprToSyntax (← inferType e)
  let resultTy ← exprToSyntax expected
  -- Match a fresh input. The result and pre-existing hypotheses may depend
  -- on the original expression; Rocq's nondependent if leaves them intact.
  elabTerm (← `((fun branchInput : $inputTy =>
    (show $resultTy from match (generalizing := false) branchInput with
      | $(mkIdent left):ident .. => $yes
      | $(mkIdent right):ident .. => $no)) ($discr))) expected

scoped macro "swap_if " s:term:max : term =>
  `(match (show Sumbool _ _ from $s) with | Sumbool.left h => Sumbool.right h | Sumbool.right h => Sumbool.left h)
scoped macro "cast_if " s:term:max : term =>
  `(decision_if% $s then Sumbool.left ?_ else Sumbool.right ?_)
scoped macro "cast_if_and " a:term:max b:term:max : term =>
  `(decision_if% $a then cast_if $b else Sumbool.right ?_)
scoped macro "cast_if_and3 " a:term:max b:term:max c:term:max : term =>
  `(decision_if% $a then cast_if_and $b $c else Sumbool.right ?_)
scoped macro "cast_if_and4 " a:term:max b:term:max c:term:max d:term:max : term =>
  `(decision_if% $a then cast_if_and3 $b $c $d else Sumbool.right ?_)
scoped macro "cast_if_and5 " a:term:max b:term:max c:term:max d:term:max e:term:max : term =>
  `(decision_if% $a then cast_if_and4 $b $c $d $e else Sumbool.right ?_)
scoped macro "cast_if_and6 " a:term:max b:term:max c:term:max d:term:max e:term:max f:term:max : term =>
  `(decision_if% $a then cast_if_and5 $b $c $d $e $f else Sumbool.right ?_)
scoped macro "cast_if_or " a:term:max b:term:max : term =>
  `(decision_if% $a then Sumbool.left ?_ else cast_if $b)
scoped macro "cast_if_or3 " a:term:max b:term:max c:term:max : term =>
  `(decision_if% $a then Sumbool.left ?_ else cast_if_or $b $c)
scoped macro "cast_if_not_or " a:term:max b:term:max : term =>
  `(decision_if% $a then cast_if $b else Sumbool.left ?_)
scoped macro "cast_if_not " a:term:max : term =>
  `(decision_if% $a then Sumbool.right ?_ else Sumbool.left ?_)

instance (priority := low) True_dec : Decision True := .left trivial
instance (priority := low) False_dec : Decision False := .right False.elim

instance not_dec {P : Prop} (p : Decision P) : Decision (¬ P) := by
  refine cast_if_not p <;> solve | assumption | exact fun hn => hn ‹P›

instance and_dec {P Q : Prop} (p : Decision P) (q : Decision Q) : Decision (P ∧ Q) := by
  refine cast_if_and p q <;> solve
    | exact ⟨‹P›, ‹Q›⟩
    | exact fun h => ‹¬ P› h.1
    | exact fun h => ‹¬ Q› h.2

instance or_dec {P Q : Prop} (p : Decision P) (q : Decision Q) : Decision (P ∨ Q) := by
  refine cast_if_or p q <;> solve
    | exact Or.inl ‹P›
    | exact Or.inr ‹Q›
    | exact fun h => h.elim ‹¬ P› ‹¬ Q›

instance impl_dec {P Q : Prop} (p : Decision P) (q : Decision Q) : Decision (P → Q) := by
  refine cast_if_not_or p q <;> solve
    | exact fun _ => ‹Q›
    | exact fun h => ‹¬ Q› (h ‹P›)
    | exact fun h => (‹¬ P› h).elim

instance iff_dec {P Q : Prop} (p : Decision P) (q : Decision Q) : Decision (P ↔ Q) :=
  match and_dec (impl_dec p q) (impl_dec q p) with
  | .left h => .left ⟨h.1, h.2⟩
  | .right h => .right fun he => h ⟨he.mp, he.mpr⟩

instance Forall_dec {A : Type u} (P : A → Prop) [d : ∀ x, Decision (P x)] :
    (xs : List A) → Decision (Forall P xs)
  | [] => .left .nil
  | x :: xs =>
    match d x with
    | .right hn => .right fun | .cons h _ => hn h
    | .left h =>
      match Forall_dec P xs with
      | .left hs => .left (.cons h hs)
      | .right hn => .right fun | .cons _ hs => hn hs

-- The source names accept decisions positionally. Lean instance search needs
-- instance-implicit prerequisites, so keep its forwarding instances private.
private instance {P : Prop} [p : Decision P] : Decision (¬ P) := not_dec p
private instance {P Q : Prop} [p : Decision P] [q : Decision Q] : Decision (P ∧ Q) := and_dec p q
private instance {P Q : Prop} [p : Decision P] [q : Decision Q] : Decision (P ∨ Q) := or_dec p q
private instance {P Q : Prop} [p : Decision P] [q : Decision Q] : Decision (P → Q) := impl_dec p q
private instance {P Q : Prop} [p : Decision P] [q : Decision Q] : Decision (P ↔ Q) := iff_dec p q

def bool_decide (P : Prop) [d : Decision P] : Bool :=
  match d with | .left _ => true | .right _ => false

theorem bool_decide_decide (P : Prop) [Decision P] :
    bool_decide P = (if AUXLib.decide P then true else false) := by cases ‹Decision P› <;> rfl

theorem decide_bool_decide (P : Prop) [d : Decision P] {X : Type u} (x1 x2 : X) :
    (if AUXLib.decide P then x1 else x2) =
      (if bool_decide P then x1 else x2) := by cases d <;> rfl

theorem bool_decide_eq_true (P : Prop) [d : Decision P] : bool_decide P = true ↔ P := by
  cases d with
  | left h => exact ⟨fun _ => h, fun _ => rfl⟩
  | right h => exact ⟨Bool.noConfusion, fun hp => (h hp).elim⟩

theorem bool_decide_eq_false (P : Prop) [d : Decision P] : bool_decide P = false ↔ ¬ P := by
  cases d with
  | left h => exact ⟨Bool.noConfusion, fun hn => (hn h).elim⟩
  | right h => exact ⟨fun _ => h, fun _ => rfl⟩

theorem bool_decide_ext (P Q : Prop) [Decision P] [Decision Q] (h : P ↔ Q) :
    bool_decide P = bool_decide Q :=
  Bool.eq_iff_iff.mpr ((bool_decide_eq_true P).trans (h.trans (bool_decide_eq_true Q).symm))

theorem bool_decide_eq_true_1 (P : Prop) [Decision P] : bool_decide P = true → P :=
  (bool_decide_eq_true P).mp
theorem bool_decide_eq_true_2 (P : Prop) [Decision P] : P → bool_decide P = true :=
  (bool_decide_eq_true P).mpr
theorem bool_decide_eq_false_1 (P : Prop) [Decision P] : bool_decide P = false → ¬ P :=
  (bool_decide_eq_false P).mp
theorem bool_decide_eq_false_2 (P : Prop) [Decision P] : ¬ P → bool_decide P = false :=
  (bool_decide_eq_false P).mpr

def trunc_dec (P : Prop) [Decision P] : Prop :=
  match AUXLib.decide P with | .left _ => True | .right _ => False

def trunc_dec_intro {P : Prop} [d : Decision P] (h : P) : trunc_dec P := by
  cases d with
  | left => exact trivial
  | right hn => exact (hn h).elim

def trunc_dec_elim {P : Prop} [d : Decision P] (h : trunc_dec P) : P := by
  cases d with
  | left hp => exact hp
  | right => exact False.elim h

theorem trunc_dec_iff (P : Prop) [Decision P] : trunc_dec P ↔ P :=
  ⟨trunc_dec_elim, trunc_dec_intro⟩
theorem trunc_dec_eq {P : Prop} [Decision P] (p q : trunc_dec P) : p = q := rfl

def proj1 {A B : Prop} (p : A ∧ B) : A := p.1
def proj2 {A B : Prop} (p : A ∧ B) : B := p.2

end AUXLib
