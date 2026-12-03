import AUXLib.Vec
import Lean

set_option warningAsError true

open AUXLib
open scoped AUXLib.VectorScope

namespace AUXLibVecReviewTests

theorem local_alias (v : vec Nat 1) : v = v := by
  let z := v
  inv_vec z
  intro a
  guard_target = v = v
  rfl

example (v : vec Nat 1) : v = v := by
  let z := v
  change z = z
  inv_vec z
  intro a
  guard_target = (a ::: vnil) = (a ::: vnil)
  rfl

example {A : Type u} (v : vec A 1) (P : vec A 1 → Prop) (hv : P v) : ∃ w, P w := by
  let z := v
  have hz : P z := hv
  inv_vec z
  intro a hz
  guard_hyp hv : P v
  guard_hyp hz : P (a ::: vnil)
  exact ⟨a ::: vnil, hz⟩

example (v : vec Nat 1) : v = v := by
  let z := v
  let z2 := z
  inv_vec z
  intro a
  rfl

example (v : vec Nat 0) : v = v := by
  let z := v
  inv_vec z
  guard_target = v = v
  rfl

example {A : Type u} (n : Nat) (v : vec A (0 + n)) : v = v := by
  let z := v
  fail_if_success inv_vec z
  guard_hyp z := v
  guard_hyp v : vec A (0 + n)
  rfl

example (v : vec Nat 1) : v = v ∧ True := by
  constructor
  · let z := v
    inv_vec z
    intro a
    rfl
  · trivial

open Lean Elab Term in
elab "vec_value_metadata% " t:term : term => do
  return mkMData {} (← elabTerm t none)

example (v : vec Nat 1) : v = v := by
  let z := v
  inv_vec (vec_value_metadata% z)
  intro a
  guard_target = v = v
  rfl

theorem nested_length (n : Nat) (v : vec Nat (0 + (1 + n))) : v = v := by
  inv_vec v
  intro a w
  guard_hyp w : vec Nat n
  rfl

theorem nested_left (n m : Nat) (v : vec Nat ((1 + n) + m)) : v = v := by
  inv_vec v
  intro a w
  guard_hyp w : vec Nat (n + m)
  rfl

example {A : Type u} (n : Nat) (v : vec A (0 + (1 + n))) :
    ∃ a w, CoqVector.cast (show 0 + (1 + n) = n + 1 by omega) v = a ::: w := by
  inv_vec v
  intro a w
  exact ⟨a, w, rfl⟩

example {A : Type u} (n m : Nat) (v : vec A ((1 + n) + m)) :
    ∃ a w, CoqVector.cast (show (1 + n) + m = (n + m) + 1 by omega) v = a ::: w := by
  inv_vec v
  intro a w
  exact ⟨a, w, rfl⟩

example {A : Type u} (n : Nat) (v : vec A (0 + (0 + (2 + n)))) :
    ∃ a b w, CoqVector.cast (show 0 + (0 + (2 + n)) = n + 2 by omega) v = a ::: b ::: w := by
  inv_vec v
  intro a b w
  guard_hyp w : vec A n
  exact ⟨a, b, w, rfl⟩

example {A : Type u} (n m : Nat) (v : vec A (((0 + (2 + n)) + m) + 0)) : v = v := by
  inv_vec v
  intro a b w
  guard_hyp w : vec A (n + m)
  rfl

example {A : Type u} (n : Nat) (v : vec A (1 + (0 + n))) (P : vec A (1 + (0 + n)) → Prop)
    (h : P v) : P v := by
  inv_vec v
  intro a w h
  guard_hyp w : vec A (0 + n)
  exact h

private abbrev nested (n : Nat) := 0 + (1 + n)

example {A : Type u} (n : Nat) (v : (fun k => vec A k) (let k := nested n; k)) : v = v := by
  inv_vec v
  intro a w
  guard_hyp w : vec A n
  rfl

example {A : Type u} (n m : Nat) (v : vec A ((0 + n) + m)) : v = v := by
  fail_if_success inv_vec v
  guard_hyp v : vec A ((0 + n) + m)
  rfl

def source_rect2 {A : Type u} {B : Type v}
    (P : ∀ n, vec A n → vec B n → Type w)
    (h0 : P 0 vnil vnil)
    (hs : ∀ n (xs : vec A n) (ys : vec B n), P n xs ys →
      ∀ a b, P (n + 1) (a ::: xs) (b ::: ys))
    {n} (xs : vec A n) (ys : vec B n) : P n xs ys :=
  vec_rect2 P h0 hs xs ys

private def rect2Pairs {A : Type u} {B : Type v} {n} (xs : vec A n) (ys : vec B n) : List (A × B) :=
  vec_rect2 (fun _ _ _ => List (A × B)) []
    (fun _ _ _ ih a b => (a, b) :: ih) xs ys

example : rect2Pairs ([# 1; 2] : vec Nat 2) [# true; false] = [(1, true), (2, false)] := rfl

example : vec_rect2 (fun _ (_ _ : vec Nat _) => Nat) 0
    (fun n _ _ ih _ _ => n + 1 + ih) [# 7; 8] [# 9; 10] = 3 := rfl

example {A : Type u} {B : Type v} {n} (xs : vec A n) (ys : vec B n) : True :=
  vec_rect2 (fun _ _ _ => True) True.intro (fun _ _ _ _ _ _ => True.intro) xs ys

example : rect2Pairs ([# ULift.{2} Nat] : vec (Type 2) 1)
    ([# ULift.{3} Bool] : vec (Type 3) 1) = [(ULift.{2} Nat, ULift.{3} Bool)] := rfl

#print axioms local_alias
#print axioms nested_length
#print axioms nested_left
#print axioms source_rect2

end AUXLibVecReviewTests
