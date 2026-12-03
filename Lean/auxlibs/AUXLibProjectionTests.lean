import AUXLib.Option
import AUXLib.ProjNotations

open AUXLib AUXLib.ProjNotations
open scoped AUXLib.ProjNotations

example (x : Type u) : is_Some (some x) := mk_is_Some _ _ rfl
example : ¬ is_Some (none : Option (Type u)) := is_Some_None
example (x : Example.StateA.StateA) : Nat := x.(err)
example (x : Example.StateB.StateB) : Bool := x.(err)
example : Example.a.(nrm) = Example.StateA.nrm Example.a := by
  guard_target =ₛ Example.StateA.nrm Example.a = Example.StateA.nrm Example.a
  rfl
example {A : Type u} {B : Type v} (f : A → B) : @HasRet A B := f
example {A : Type u} {B : Type v} (f : A → B) (x : A) :
    @get_cnt A B ⟨f⟩ x = f x := rfl

private def c := 1
private def d := c
private def e := d
private def result : Nat := by red_twice e
example : result = c := by unfold result; guard_target =ₛ c = c; rfl
private def matchResult : Nat := by red_twice (match true with | true => e | false => d)
example : matchResult = c := by unfold matchResult; guard_target =ₛ c = c; rfl
private def yes := true
private def yes' := yes
private def discrResult : Nat := by red_twice (match yes' with | true => e | false => d)
example : discrResult = e := by unfold discrResult; guard_target =ₛ e = e; rfl
private def ifResult : Nat := by red_twice (if true then e else d)
private def ifDiscrResult : Nat := by red_twice (if yes' then e else d)
example : ifResult = c := by unfold ifResult; guard_target =ₛ c = c; rfl
example : ifDiscrResult = e := by unfold ifDiscrResult; guard_target =ₛ e = e; rfl
example (_b : Bool) : Nat := by
  fail_if_success red_twice (match _b with | true => e | false => d)
  exact 0
/-- info: Example.a.(nrm) : Nat -/
#guard_msgs in
#check Example.StateA.nrm Example.a
/-- info: Example.b.(err) : Bool -/
#guard_msgs in
#check Example.StateB.err Example.b
example : Nat := by
  fail_if_success red_twice 0
  exact 0
