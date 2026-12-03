import AUXLib.Bool
import AUXLib.Tactics
import AUXLib.Vec
import AUXLib.MonotonicList
import AUXLibCompletionAPI

set_option warningAsError true

open AUXLib
open scoped AUXLib.VectorScope

private abbrev VecAlias (A : Type u) (n : Nat) := vec A n
private abbrev ArrowAlias (P Q : Prop) := P → Q

open Lean Elab Term in
elab "aux_metadata% " t:term : term => do
  let e ← elabTerm t none
  return e.getAppArgs.foldl (fun f a => mkMData {} (mkApp f (mkMData {} a)))
    (mkMData {} e.getAppFn)

example {P Q : Prop} (H : aux_metadata% (ArrowAlias P Q)) (hp : P) : Q := by
  prep_from H
  · exact hp
  · exact H

example {A : Type u} (v : aux_metadata% (VecAlias A 2)) : ∃ a b, v = [# a; b] := by
  inv_vec v
  intro a b
  exact ⟨a, b, rfl⟩

example {A : Type u} (v : (fun n => vec A n) 2) : ∃ a b, v = [# a; b] := by
  inv_vec v
  intro a b
  exact ⟨a, b, rfl⟩

example {A : Type u} (v : (let n := 2; vec A n)) : ∃ a b, v = [# a; b] := by
  inv_vec v
  intro a b
  exact ⟨a, b, rfl⟩

private def patternVector {A : Type u} : {n : Nat} → vec A n → List A
  | _, vnil => []
  | _, vcons x xs => x :: patternVector xs

example : patternVector ([# 2; 4] : vec Nat 2) = [2, 4] := rfl

example (R : Int → Int → Prop) (l : List Int) (h : mono_chain R l) : True :=
  match h with
  | mono_chain_nil _ => True.intro
  | mono_chain_cons _ _ _ _ _ => True.intro

example (l : List Int) (h : mono_inc_ind l) : True :=
  match h with
  | mono_inc_ind_nil => True.intro
  | mono_inc_ind_cons _ _ _ _ => True.intro

example {P Q : Prop} (H : P → Q) (hp : P) : Q := by
  prep_from H
  · guard_target = P
    exact hp
  · guard_hyp H : Q
    fail_if_success guard_hyp Htmp : P
    exact H

example {P Q R : Prop} (H : P → Q → R) (hp : P) (hq : Q) : R ∧ True := by
  constructor
  · prep_from H
    · exact hp
    · prep_from H
      · exact hq
      · exact H
  · trivial

example {P : Prop} (h : P) : P := by
  fail_if_success prep_from h
  exact h

example (_H : ∀ n : Nat, n = n) : True := by
  fail_if_success prep_from _H
  trivial

example (H : Nat → Nat) : Nat := by
  prep_from H
  · exact 4
  · exact H

example {A : Type u} (v : vec A 0) : v = [#] := by
  inv_vec v
  rfl

example : ([# 1; 2] : vec Nat 2) = [# 1; 2] := by
  inv_vec ([# 1; 2] : vec Nat 2)
  intro a b
  rfl

example (P : vec Nat 2 → Prop) (h : P [# 1; 2]) : P [# 1; 2] := by
  inv_vec ([# 1; 2] : vec Nat 2)
  intro a b h
  exact h

example {A : Type u} (v : vec A 2) : ∃ a b, v = [# a; b] := by
  inv_vec v
  intro a b
  exact ⟨a, b, rfl⟩

example {A : Type u} {n : Nat} (v : vec A (n + 1)) : ∃ a w, v = a ::: w := by
  inv_vec v
  intro a w
  exact ⟨a, w, rfl⟩

example {A : Type u} {n : Nat} (v : vec A (1 + n)) :
    ∃ a w, CoqVector.cast (Nat.add_comm 1 n) v = a ::: w := by
  inv_vec v
  intro a w
  exact ⟨a, w, rfl⟩

example {A : Type u} {n : Nat} (v : vec A (1 + n)) : v = v := by
  inv_vec v
  intro a w
  rfl

example {A : Type u} {n : Nat} (v : vec A (2 + n)) :
    ∃ a b w, CoqVector.cast (Nat.add_comm 2 n) v = a ::: b ::: w := by
  inv_vec v
  intro a b w
  exact ⟨a, b, w, rfl⟩

example {A : Type u} {n : Nat} (v : vec A n) : v = v := by
  fail_if_success inv_vec v
  rfl

example (v : Nat) : v = v := by
  fail_if_success inv_vec v
  rfl

example {A : Type u} (v : vec A 1) (P : vec A 1 → Prop) (hv : P v) : P v := by
  inv_vec v
  intro a hv
  exact hv

example : ([# 1; 2] +++ [# 3] : vec Nat 3) = [# 1; 2; 3] := rfl
example : ((:::) 1 [# 2] : vec Nat 2) = [# 1; 2] := rfl
example : ((1 :::.) [# 2] : vec Nat 2) = [# 1; 2] := rfl
example : ((.::: [# 2]) 1 : vec Nat 2) = [# 1; 2] := rfl
example : ((+++) [# 1] [# 2] : vec Nat 2) = [# 1; 2] := rfl
example : (([# 1] +++.) [# 2] : vec Nat 2) = [# 1; 2] := rfl
example : ((.+++ [# 2]) [# 1] : vec Nat 2) = [# 1; 2] := rfl
example : vmap (· + 1) ([# 1; 2] : vec Nat 2) = [# 2; 3] := rfl
example : CoqVector.nth ([# 5; 8] : vec Nat 2) (.FS .F1) = 8 := rfl
example : vexistsb (· == 2) ([# 1; 2] : vec Nat 2) = true := rfl
example : vforallb (· == 2) ([# 1; 2] : vec Nat 2) = false := rfl
example : AUXLib.find (· > 1) ([# 3; 2; 4] : vec Nat 3) = some 3 := rfl
example : AUXLib.find (· > 9) ([# 3; 2; 4] : vec Nat 3) = none := rfl
example : decide (([# 1; 2] : vec Nat 2) = [# 1; 2]) = true := rfl
example : decide (([# 1; 2] : vec Nat 2) = [# 1; 3]) = false := rfl

example : @decide _ (fin_eqdec (.FS .F1) (.F1 : CoqFin.t 2)) = false := rfl
example : @decide _ (vector_eqdec ([# 1; 2] : vec Nat 2) [# 1; 3]) = false := rfl
example : @decide _ (option_eqdec (some 4) (some 4 : Option Int)) = true := rfl
example : @decide _ (Z_eqdec (-5) 5) = false := rfl
example : @decide _ (Pos_eqdec .xH .xH) = true := rfl
example : @decide _ (ident_eqdec .xH (.xO .xH)) = false := rfl

example {A : Type u} [EqDec A] : EqDec (Option (vec A 2)) := inferInstance
example {A : Type u} [EqDec A] {P : A → Type v} {p : A} {x y : P p}
    (h : Sigma.mk p x = Sigma.mk p y) : x = y := inj_pair2_eqdec h

example {A : Type u} [EqDec A] (x y : A) (h : x = y) : equiv_decb x y = true := by
  fail_if_success solve | simp only []
  exact eq_equiv_decb_true x y h

example {A : Type u} {B : Type v}
    (P : ∀ n, vec A n → vec B n → Type w)
    (base : P 0 vnil vnil)
    (step : ∀ n (xs : vec A n) (ys : vec B n), P n xs ys →
      ∀ a b, P (n + 1) (a ::: xs) (b ::: ys)) {n} (xs : vec A n) (ys : vec B n) : P n xs ys :=
  vec_rect2 P base step xs ys

example : vec_S_inv (fun _ : vec Nat 1 => Nat) (fun x _ => x) [# 7] = 7 := rfl
example : vec_0_inv (fun _ : vec (Type 2) 0 => Nat) 3 vnil = 3 := rfl

example : mono_inc [-3, 0, 4] := by
  repeat rw [mono_inc_cons]
  exact ⟨.cons (by decide) (.cons (by decide) .nil),
    ⟨.cons (by decide) .nil, ⟨.nil, mono_inc_nil⟩⟩⟩

example : mono_nondec [2, 2] ∧ ¬mono_inc [2, 2] := by
  constructor
  · rw [mono_nondec_cons]; exact ⟨.cons (by omega) .nil, mono_nondec_single 2⟩
  · intro h
    have := h 0 1 (by omega) (by omega) (by decide)
    change (2 : Int) < 2 at this
    omega

example {A : Type u} {B : Type v} (f : A → B) {n} (v : vec A n) (i : CoqFin.t n) :
    CoqVector.nth (vmap f v) i = f (CoqVector.nth v i) := nth_map f v i

#print axioms AUXLib.mono_chain_iff_index
#print axioms AUXLib.nth_map
#print axioms AUXLib.K_dec_on

example : vforall (fun x : Nat => x < 3) [# 1; 2] := ⟨by decide, by decide, trivial⟩
example : vforall (fun _ : Nat => False) [#] := trivial
example : ([# 10; 20])[@ CoqFin.FS CoqFin.F1] = 20 := rfl
example {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C)
    {n} (xs : vec A n) : vmap g (vmap f xs) = vmap (fun x => g (f x)) xs :=
  AUXLib.map_map f g xs
example : decide ((⟨true, 1⟩ : Sigma (fun _ : Bool => Nat)) = ⟨true, 1⟩) = true := rfl
example : decide ((⟨true, 1⟩ : Sigma (fun _ : Bool => Nat)) = ⟨true, 2⟩) = false := rfl
example : decide ((⟨true, 1⟩ : Sigma (fun _ : Bool => Nat)) = ⟨false, 1⟩) = false := rfl
#print axioms AUXLib.sigT_eqdec
#print axioms AUXLib.map_map


section TacticsSourceUpdate
private def AndAlias (P Q : Prop) := P ∧ Q
private def OrAlias (P Q : Prop) := P ∨ Q

example (P Q R : Prop) (p : P) (q : Q) (r : R) : (P ∧ Q) ∧ R := by
  split_and?
  · exact p
  · exact q
  · exact r
example (P Q : Prop) (p : P) (q : Q) : AndAlias P Q := by
  fail_if_success split_and
  split_and?
  split_and!
  · exact p
  · exact q
example : True := by
  fail_if_success split_and
  fail_if_success split_and!
  split_and?
  trivial
example (P Q R S : Prop) (p : P) (q : Q) (rs : R ∧ S) : (P ∧ Q) ∧ (R ∧ S) := by
  constructor
  split_and?
  · exact p
  · exact q
  · exact rs
example (P Q : Prop) (h : AndAlias P Q) : P := by
  destruct_and? h
  fail_if_success assumption
  destruct_and! h
  assumption
example (P Q : Prop) (h : AndAlias P Q) : P := by
  fail_if_success destruct_and!
  destruct_and! h
  assumption
example (P Q : Prop) (h : True ∧ (P ∧ Q)) : Q := by
  destruct_and_go h
  assumption
example (P : Prop) (_h : True) (p : P) : P := by
  destruct_and! _h
  fail_if_success exact _h
  fail_if_success destruct_and! p
  exact p
example (P Q R : Prop) (h : (P ∨ False) ∨ Q) (hp : P → R) (hq : Q → R) : R := by
  destruct_or? h
  · exact hp h
  · exact hq h
example (P Q : Prop) (h : OrAlias P Q) : Q ∨ P := by
  destruct_or? h
  fail_if_success assumption
  destruct_or! h
  · exact Or.inr h
  · exact Or.inl h
example (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by
  destruct_or!
  · exact Or.inr h
  · exact Or.inl h
example (P : Prop) (p : P) : P := by
  fail_if_success destruct_or! p
  fail_if_success destruct_or!
  destruct_or?
  exact p
example (P : Prop) (h : False) : P := by destruct_or! h
example (b : Bool) : (match b with | true => 1 | false => 2) > 0 := by
  case_match eqn: Hb
  all_goals first | exact Nat.zero_lt_succ _
example (n : Nat) (h : (match n with | 0 => False | _ + 1 => True)) : n > 0 := by
  case_match eqn: Hn
  · exact False.elim h
  · exact Nat.zero_lt_succ _
example (f : Nat → Bool) (n : Nat) :
    (match f n with | true => 1 | false => 2) > 0 := by
  case_match eqn: Hfn
  all_goals
    first | have : f n = false := Hfn | have : f n = true := Hfn
    exact Nat.zero_lt_succ _
example : True := by
  fail_if_success case_match
  trivial

open Lean Elab Tactic in
elab "source_intro_forward" "(" xs:ident* ")" : tactic =>
  AUXLib.Tactics.ltac1_list_iter (fun (x : Lean.TSyntax `ident) => do evalTactic (← `(tactic| intro $x:ident))) xs.toList
open Lean Elab Tactic in
elab "source_intro_reverse" "(" xs:ident* ")" : tactic =>
  AUXLib.Tactics.ltac1_list_rev_iter (fun (x : Lean.TSyntax `ident) => do evalTactic (← `(tactic| intro $x:ident))) xs.toList
open Lean Elab Tactic in
elab "source_empty_callback" : tactic =>
  AUXLib.Tactics.with_ltac1_nil (α := Nat) fun xs => do
    unless xs.isEmpty do throwError "expected an empty list"
    evalTactic (← `(tactic| exact True.intro))
open Lean Elab Tactic in
elab "source_branch_callback" : tactic =>
  AUXLib.Tactics.ltac1_list_iter (fun n => do
    if n == 0 then evalTactic (← `(tactic| constructor))
    else evalTactic (← `(tactic| exact True.intro))) [0, 1]
example : ∀ a b : Nat, a = a ∧ b = b := by
  source_intro_forward (a b)
  exact ⟨rfl, rfl⟩
example : ∀ a : Nat, ∀ b : Bool, a = a ∧ b = b := by
  source_intro_reverse (b a)
  have : Nat := a
  have : Bool := b
  exact ⟨rfl, rfl⟩
example : True := by source_empty_callback
example : (True ∧ True) ∧ True := by
  constructor
  source_branch_callback
  trivial

-- Failure must allow the enclosing try to restore both context and goal queue.
open Lean Elab Tactic in
elab "source_fail_callback" : tactic =>
  AUXLib.Tactics.ltac1_list_iter (fun n => do
    if n == 0 then evalTactic (← `(tactic| intro consumed))
    else throwError "intentional callback failure") [0, 1]
example : True → True := by
  fail_if_success source_fail_callback
  intro h
  exact h
example (P Q : Prop) (h : P) : P ∧ Q → P := by
  fail_if_success destruct_and! h
  intro _
  exact h
-- Global ! does not normalize aliases, whereas the named ! form does.
example (P Q : Prop) (h : OrAlias P Q) : Q ∨ P := by
  fail_if_success destruct_or!
  destruct_or! h
  · exact Or.inr h
  · exact Or.inl h
-- A genuinely dependent context must survive conjunction elimination.
example (P Q : Prop) (h : P ∧ Q) (R : P ∧ Q → Prop) (hr : R h) : ∃ x, R x := by
  destruct_and! h
  exact ⟨_, hr⟩
-- Hypotheses are searched before the conclusion's separate discriminant.
example (a b : Bool) (h : match a with | true => True | false => False) :
    (match b with | true => 1 | false => 2) > 0 := by
  case_match eqn: Ha
  · have : a = true := Ha
    case_match
    all_goals exact Nat.zero_lt_succ _
  · exact False.elim h
example (b : Bool) : (match b with | true => True | false => True) := by
  case_match eqn: Hb
  · have : b = true := Hb
    trivial
  · have : b = false := Hb
    trivial
example (o : Option Nat) : (match o with | some n => n = n | none => True) := by
  case_match eqn: Ho
  · have : ∃ n, o = some n := ⟨_, Ho⟩
    rfl
  · have : o = none := Ho
    trivial
example (P : Prop) (d : Decidable P) :
    (match d with | .isTrue _ => P | .isFalse _ => ¬P) := by
  case_match
  all_goals assumption
end TacticsSourceUpdate

section DecisionContracts

check_aux_completion AUXLib.Decision "def" AUXLib.Decision
check_aux_completion AUXLib.decide "def" AUXLib.Decision
check_aux_completion AUXLib.True_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.True_dec
check_aux_completion AUXLib.False_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.False_dec
check_aux_completion AUXLib.not_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.not_dec
check_aux_completion AUXLib.and_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.and_dec
check_aux_completion AUXLib.or_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.or_dec
check_aux_completion AUXLib.impl_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.impl_dec
check_aux_completion AUXLib.iff_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.iff_dec
check_aux_completion AUXLib.Forall_dec "def" AUXLib.Decision
check_aux_completion_instance AUXLib.Forall_dec
check_aux_completion AUXLib.bool_decide "def" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_decide "theorem" AUXLib.Decision
check_aux_completion AUXLib.decide_bool_decide "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_true "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_false "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_ext "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_true_1 "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_true_2 "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_false_1 "theorem" AUXLib.Decision
check_aux_completion AUXLib.bool_decide_eq_false_2 "theorem" AUXLib.Decision
check_aux_completion AUXLib.trunc_dec "def" AUXLib.Decision
check_aux_completion AUXLib.trunc_dec_intro "def" AUXLib.Decision
check_aux_completion AUXLib.trunc_dec_elim "def" AUXLib.Decision
check_aux_completion AUXLib.trunc_dec_iff "theorem" AUXLib.Decision
check_aux_completion AUXLib.trunc_dec_eq "theorem" AUXLib.Decision
check_aux_completion AUXLib.proj1 "def" AUXLib.Decision
check_aux_completion AUXLib.proj2 "def" AUXLib.Decision
check_aux_completion AUXLib.eqdec_as_decision "def" AUXLib.EqDec
check_aux_completion_instance AUXLib.eqdec_as_decision

open scoped AUXLib

private def castBranch {P Q : Prop} (s : Sumbool P Q) : Sumbool P Q := by
  refine cast_if s <;> assumption

private def castAll6 {P : Prop} (p : Decision P) : Decision P := by
  refine cast_if_and6 p p p p p p <;> assumption

private def castAny3 {P : Prop} (p : Decision P) : Decision P := by
  refine cast_if_or3 p p p <;> assumption

example {P Q : Prop} (h : Q) : swap_if (Sumbool.right h : Sumbool P Q) = Sumbool.left h := rfl
example {A : Type u} [d : EqDec A] (x y : A) : Sumbool (x ≠ y) (x = y) := swap_if (d x y)
example {P Q : Prop} (h : Q) : (if (Sumbool.right h : Sumbool P Q) then 1 else 2) = 2 := rfl
example {A : Type u} {R : A → A → Prop} [AUXLib.Equivalence R] (d : ∀ x y, Decision (R x y)) : EqDec A R :=
  fun x y => d x y
example {P : Prop} (d : Decision P) : ((d : Decidable P) : Decision P) = d := by cases d <;> rfl
example {P : Prop} (d : Decidable P) : ((d : Decision P) : Decidable P) = d := by cases d <;> rfl
example {P Q : Prop} (h : P) : castBranch (Sumbool.left h : Sumbool P Q) = .left h := rfl
example : castAll6 True_dec = .left trivial := rfl
example : castAll6 False_dec = .right id := rfl
example : castAny3 True_dec = .left trivial := rfl
example : castAny3 False_dec = .right id := rfl

-- A two-constructor input need not be a decision or even contain proofs.
private def tagBool (b : Bool) : Sumbool True True := by
  refine cast_if b <;> trivial
example (b : Bool) (P : Bool → Prop) (h : P b) : Sumbool (P b) (P b) := by
  refine cast_if b <;> exact (show P b from h)
example : tagBool true = .left trivial := rfl
example : tagBool false = .right trivial := rfl

example {P Q : Prop} (q : Decision Q) (hn : ¬ P) :
    and_dec (.right hn) q = .right (fun h => hn h.1) := rfl
example {P Q : Prop} (p : Decision P) (hq : Q) :
    or_dec (.left hq) p = .left (Or.inl hq) := rfl
example {P Q : Prop} [Decision P] [Decision Q] : Decision ((¬ P ∨ Q) ↔ (P → Q)) := inferInstance
example : bool_decide ((True ∨ False) ∧ ¬ False) = true := rfl
example : bool_decide (True → False) = false := rfl
example : bool_decide (False ↔ False) = true := rfl
example : trunc_dec True = True := rfl
example : trunc_dec False = False := rfl
example {P : Prop} [Decision P] (h : P) : trunc_dec_elim (trunc_dec_intro h) = h := rfl
example (X Y : Type u) : decide_bool_decide True X Y = rfl := rfl

private def sameFirst (x y : Bool × Nat) : Prop := x.1 = y.1
private instance : AUXLib.Equivalence sameFirst where
  refl _ := rfl
  symm _ _ := Eq.symm
  trans _ _ _ := Eq.trans
private instance : EqDec (Bool × Nat) sameFirst := fun x y => inferInstanceAs (Decidable (x.1 = y.1))

example : ((true, 0) : Bool × Nat) ≠ (true, 1) := by decide
example : bool_decide (sameFirst (true, 0) (true, 1)) = true := rfl
example : bool_decide (sameFirst (true, 0) (false, 0)) = false := rfl
example : bool_decide (Forall (sameFirst (true, 0)) [(true, 1), (false, 1)]) = false := rfl
example : bool_decide (Forall (sameFirst (true, 0)) [(true, 1), (true, 2)]) = true := rfl
example {A : Type u} (P : A → Prop) [d : ∀ x, Decision (P x)] :
    Forall_dec P [] = .left .nil := rfl
example (xs : List (Type u)) (X : Type u) :
    @bool_decide (Forall (fun _ : Type u => False) (X :: xs))
      (@Forall_dec _ _ (fun _ => False_dec) _) = false := rfl
example {A : Type u} {R : A → A → Prop} [AUXLib.Equivalence R] [d : EqDec A R] (x y : A) :
    eqdec_as_decision x y = (match d x y with | .isTrue h => .left h | .isFalse h => .right h) := by
  unfold eqdec_as_decision
  cases d x y <;> rfl
example {A : Type u} {R : A → A → Prop} [AUXLib.Equivalence R] [d : EqDec A R] (x y : A) :
    eqdec_as_decision x y = (d x y : Decision (R x y)) := rfl
example : True := by
  fail_if_success let _ := EqDec Nat (· < ·)
  trivial
example {A : Type u} [EqDec A] (x y : A) : Decision (x = y) := inferInstance

#print axioms AUXLib.Forall_dec
#print axioms AUXLib.eqdec_as_decision
end DecisionContracts
