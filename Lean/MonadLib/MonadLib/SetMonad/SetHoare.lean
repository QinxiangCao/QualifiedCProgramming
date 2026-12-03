import MonadLib.SetMonad.SetBasic

namespace MonadLib.SetMonad
open AUXLib FP

local notation "bindP" => SetMonad.bind _ _
local notation "retP" => SetMonad.ret _



def Hoare {A : Type u} (c : program A) (P : A → Prop) : Prop :=
  ∀ a, c a → P a

section
variable {A : Type u} {B : Type v}

theorem Hoare_bind (f : program A) (g : A → program B) (P : A → Prop) (Q : B → Prop)
    (hf : Hoare f P) (hg : ∀ a, P a → Hoare (g a) Q) : Hoare (bindP f g) Q :=
  fun b ⟨a, ha, hb⟩ => hg a (hf a ha) b hb

theorem Hoare_ret (a : A) (P : A → Prop) (h : P a) : Hoare (retP a) P := fun _ he => he ▸ h

theorem Hoare_conseq (f : program A) (P Q : A → Prop) (h : ∀ a, P a → Q a)
    (hf : Hoare f P) : Hoare f Q := fun a ha => h a (hf a ha)

theorem Hoare_conj (f : program A) (P Q : A → Prop) (hp : Hoare f P) (hq : Hoare f Q) :
    Hoare f (fun a => P a ∧ Q a) := fun a h => ⟨hp a h, hq a h⟩

theorem Hoare_choice (f g : program A) (P : A → Prop) (hf : Hoare f P) (hg : Hoare g P) :
    Hoare (choice f g) P := fun a h => h.elim (hf a) (hg a)

theorem Hoare_assume {_Sigma : Type u} (Q : Prop) : Hoare (test Q) (fun _ => Q) := fun _ h => h

theorem Hoare_assume_bind (P : Prop) (f : program A) (Q : A → Prop) (h : P → Hoare f Q) :
    Hoare (bindP (test P) fun _ => f) Q := fun a ⟨_, hp, ha⟩ => h hp a ha

theorem Hoare_any (A : Type u) : Hoare (any A) (fun _ => True) := fun _ _ => trivial

theorem Hoare_any_bind (f : A → program B) (P : B → Prop) (h : ∀ a, Hoare (f a) P) :
    Hoare (bindP (any A) f) P := fun b ⟨a, _, hb⟩ => h a b hb

def continue_case : CntOrBrk A B → program A
  | .by_continue a => retP a
  | .by_break _ => Sets.empty

def break_case : CntOrBrk A B → program B
  | .by_continue _ => Sets.empty
  | .by_break b => retP b

private abbrev casesPost (P : A → Prop) (Q : B → Prop) : CntOrBrk A B → Prop
  | .by_continue a => P a
  | .by_break b => Q b

theorem Hoare_sum (c : program (CntOrBrk A B)) (Q : A → Prop) (R : B → Prop)
    (hc : Hoare (bindP c continue_case) Q) (hb : Hoare (bindP c break_case) R) :
    Hoare c (casesPost Q R) := by
  rintro (a | b) h
  · exact hc a ⟨_, h, rfl⟩
  · exact hb b ⟨_, h, rfl⟩

theorem Hoare_empty (P : A → Prop) : Hoare Sets.empty P := fun _ h => False.elim h

theorem Hoare_equiv_iff (f g : program A) (P : A → Prop) (he : Sets.equiv f g) :
    Hoare f P ↔ Hoare g P :=
  ⟨fun hf a h => hf a ((he a).mpr h), fun hg a h => hg a ((he a).mp h)⟩

instance Hoare_equiv_iff_Proper : Proper (Sets.equiv ==> Eq ==> Iff) (@Hoare A) :=
  ⟨fun f g he P _ h => h ▸ Hoare_equiv_iff f g P he⟩

end

section
variable {A B : Type}

theorem Hoare_fix (P : A → Prop) (Q : A → B → Prop) (f : (A → program B) → A → program B)
    (a : A) (step : ∀ W, (∀ x, P x → Hoare (W x) (Q x)) → ∀ x, P x → Hoare (f W x) (Q x))
    (ha : P a) : Hoare (Lfix f a) (Q a) := by
  intro b
  rintro ⟨n, h⟩
  induction n generalizing a b with
  | zero => exact False.elim h
  | succ n ih => exact step _ (fun x hx y hy => ih x hx y hy) a ha b h

theorem Hoare_fix' (P : A → Prop) (Q : B → Prop) (f : (A → program B) → A → program B)
    (a : A) (step : ∀ W, (∀ x, P x → Hoare (W x) Q) → ∀ x, P x → Hoare (f W x) Q)
    (ha : P a) : Hoare (Lfix f a) Q := Hoare_fix P (fun _ => Q) f a step ha

theorem Hoare_Rec (P : A → Prop) (Q : A → B → Prop) (f : (A → program B) → A → program B)
    (a : A) (step : ∀ W, (∀ x, P x → Hoare (W x) (Q x)) → ∀ x, P x → Hoare (f W x) (Q x))
    (ha : P a) : Hoare (Rec f a) (Q a) := Hoare_fix P Q f a step ha

theorem Hoare_repeat_break' (body : A → program (CntOrBrk A B)) (P : A → Prop) (Q : B → Prop)
    (hs : ∀ a, P a → Hoare (body a) (casesPost P Q)) :
    ∀ a, P a → Hoare (repeat_break body a) Q := by
  intro a ha
  apply Hoare_fix' P Q _ a _ ha
  intro W ih x hx b
  rintro ⟨y, hy, hb⟩
  have h := hs x hx y hy
  cases y with
  | by_continue x' => exact ih x' h b hb
  | by_break b' => exact Hoare_ret b' Q h b hb

theorem Hoare_range_iter (f : Nat → A → program A) (P : Nat → A → Prop) (lo hi : Nat)
    (hle : lo ≤ hi)
    (hs : ∀ i, lo ≤ i ∧ i < hi → ∀ a, P i a → Hoare (f i a) (P (i+1))) :
    ∀ a, P lo a → Hoare (range_iter lo hi f a) (P hi) := by
  intro a ha
  apply Hoare_fix' (fun (i,b) => lo ≤ i ∧ i ≤ hi ∧ P i b) (P hi) _ (lo,a) _ ⟨Nat.le_refl _, hle, ha⟩
  rintro W ih ⟨i,b⟩ ⟨hlo,hhi,hp⟩ c (⟨_,hlt,b',hb',hw⟩ | ⟨_,hge,he⟩)
  · exact ih (i+1,b') ⟨by omega, hlt, hs i ⟨hlo,hlt⟩ b hp b' hb'⟩ c hw
  · have eq : i = hi := Nat.le_antisymm hhi hge
    exact Hoare_ret b (P hi) (eq ▸ hp) c he

theorem Hoare_range_iter_break' (f : Nat → A → program (CntOrBrk A B)) (P : Nat → A → Prop)
    (Q : B → Prop) (lo hi : Nat) (hle : lo ≤ hi)
    (hs : ∀ i, lo ≤ i ∧ i < hi → ∀ a, P i a → Hoare (f i a) (casesPost (P (i+1)) Q)) :
    ∀ a, P lo a → Hoare (range_iter_break lo hi f a) (casesPost (P hi) Q) := by
  intro a ha
  apply Hoare_fix' (fun (i,b) => lo ≤ i ∧ i ≤ hi ∧ P i b) (casesPost (P hi) Q) (range_iter_break_f hi f) (lo,a) _ ⟨Nat.le_refl _, hle, ha⟩
  rintro W ih ⟨i,b⟩ ⟨hlo,hhi,hp⟩ c (⟨_,hlt,res,hr,hw⟩ | ⟨_,hge,he⟩)
  · have h := hs i ⟨hlo,hlt⟩ b hp res hr
    cases res with
    | by_continue b' => exact ih (i+1,b') ⟨by omega, hlt, h⟩ c hw
    | by_break r =>
      change CntOrBrk.by_break r = c at hw
      cases hw
      exact h
  · have eq : i = hi := Nat.le_antisymm hhi hge
    change CntOrBrk.by_continue b = c at he
    cases he
    exact eq ▸ hp

theorem Hoare_repeat_break (body : A → program (CntOrBrk A B)) (P : A → Prop) (Q : B → Prop)
    (hc : ∀ a, P a → Hoare (bindP (body a) continue_case) P)
    (hb : ∀ a, P a → Hoare (bindP (body a) break_case) Q) :
    ∀ a, P a → Hoare (repeat_break body a) Q :=
  Hoare_repeat_break' body P Q fun a ha => Hoare_sum _ _ _ (hc a ha) (hb a ha)

theorem Hoare_range_iter_break (f : Nat → A → program (CntOrBrk A B)) (P : Nat → A → Prop)
    (Q : B → Prop) (lo hi : Nat) (hle : lo ≤ hi)
    (hc : ∀ i, lo ≤ i ∧ i < hi → ∀ a, P i a → Hoare (bindP (f i a) continue_case) (P (i+1)))
    (hb : ∀ i, lo ≤ i ∧ i < hi → ∀ a, P i a → Hoare (bindP (f i a) break_case) Q) :
    ∀ a, P lo a → Hoare (range_iter_break lo hi f a) (casesPost (P hi) Q) :=
  Hoare_range_iter_break' f P Q lo hi hle fun i hi' a ha =>
    Hoare_sum _ _ _ (hc i hi' a ha) (hb i hi' a ha)

end

theorem Hoare_list_iter {A : Type u} {B : Type v} (f : A → B → program B) (P : List A → B → Prop)
    (step : ∀ b p a, P p b → Hoare (f a b) (P (p ++ [a]))) (b : B) (l : List A) (hb : P [] b) :
    Hoare (list_iter f l b) (P l) := by
  have aux (xs : List A) : ∀ b p, P p b → Hoare (list_iter f xs b) (P (p ++ xs)) := by
    induction xs with
    | nil => intro b p h; simpa using Hoare_ret b (P p) h
    | cons x xs ih =>
      intro b p h
      apply Hoare_bind (f x b) (list_iter f xs) (P (p ++ [x])) (P (p ++ x :: xs)) (step b p x h)
      intro b' h'
      simpa [List.append_assoc] using ih b' (p ++ [x]) h'
  exact aux l b [] hb

private theorem set_ext {A : Type u} {f g : program A} (h : Sets.equiv f g) : f = g :=
  funext fun a => propext (h a)

-- Only normalize a bind when its source really has the matching head. Blind rewriting
-- under Hoare's reducible predicate can repeatedly instantiate unrelated programs.
open Lean Meta Elab Tactic in
private partial def exposeHead (e : Expr) (heads : List Name) : MetaM Expr := do
  let e := e.cleanupAnnotations.headBeta
  if heads.contains (e.getAppFn.constName?.getD .anonymous) then return e
  if (← matchMatcherApp? e).isSome then return e
  if e.isLet then return ← exposeHead (← zetaReduce e) heads
  if let some var := e.getAppFn.fvarId? then
    if let some value := (← var.getDecl).value? (allowNondep := true) then
      return ← exposeHead (mkAppN value e.getAppArgs) heads
  if let some e' ← unfoldDefinition? e then
    return ← exposeHead e' heads
  return e

open Lean Meta Elab Tactic in
scoped elab "hoare_bind " h:term : tactic => withMainContext do
  let goal ← exposeHead (← instantiateMVars (← getMainTarget)) [``Hoare]
  unless goal.getAppFn.isConstOf ``Hoare do throwError "expected a set Hoare goal"
  let c ← exposeHead goal.getAppArgs[goal.getAppNumArgs-2]! [``SetMonad.bind, ``MonadLib.bind]
  unless c.getAppNumArgs ≥ 2 && (c.getAppFn.isConstOf ``SetMonad.bind || c.getAppFn.isConstOf ``MonadLib.bind) do
    throwError "expected a set bind"
  let first ← Term.exprToSyntax c.getAppArgs[c.getAppNumArgs-2]!
  let next ← Term.exprToSyntax c.getAppArgs.back!
  let post ← Term.exprToSyntax goal.getAppArgs.back!
  evalTactic (← `(tactic| apply Hoare_bind $first $next _ $post))
  evalTactic (← `(tactic| case' hg => intro _ _))
  evalTactic (← `(tactic| case' hf => apply $h))
scoped macro "hoare_conj" : tactic =>
  `(tactic| (apply Hoare_conj; case' hq => repeat' apply Hoare_conj))
scoped macro "monad_law" : tactic =>
  `(tactic| try simp only [set_ext (bind_assoc _ _ _ _ _ _), set_ext (bind_ret_l _ _ _ _), set_ext (bind_ret_r _ _)])
scoped macro "intro_bound" : tactic => `(tactic| intros)
scoped macro "monad_equiv" : tactic =>
  `(tactic|
    (try simp only [«continue», «break», continue_case, break_case,
      set_ext (bind_assoc _ _ _ _ _ _), set_ext (bind_ret_l _ _ _ _), set_ext (bind_ret_r _ _)]) <;>
    repeat' first
      | assumption
      | exact Sets_equiv_refl _
      | rfl
      | apply (bind_congr _ _).proper
      | intro)
private theorem hoare_equiv_of {A : Type u} {p q : program A} {P : A → Prop}
    (h : Hoare p P) (he : Sets.equiv p q) : Hoare q P := (Hoare_equiv_iff p q P he).mp h

scoped macro "hoare_apply " h:term : tactic =>
  `(tactic|
    (apply hoare_equiv_of
     case' h => apply $h <;> try first | assumption | solve_by_elim
     case' he => monad_equiv))
scoped macro "hoare_rec " p:term:max q:term:max : tactic =>
  `(tactic| apply Hoare_Rec $p $q)
syntax "set_hoare_step" : tactic
syntax "set_hoare_auto_step" : tactic
open Lean Meta Elab Tactic in
private def runHoareStep (recursiveAuto : Bool) : TacticM Unit := withMainContext do
  let recur ← if recursiveAuto then `(tactic| set_hoare_auto_step) else `(tactic| set_hoare_step)
  let goal ← exposeHead (← instantiateMVars (← getMainTarget)) [``Hoare]
  unless goal.getAppFn.isConstOf ``Hoare do throwError "expected a set Hoare goal"
  let heads := [``SetMonad.bind, ``MonadLib.bind, ``SetMonad.ret, ``MonadLib.ret,
    ``choice, ``test, ``any, ``Sets.empty]
  let p ← exposeHead goal.getAppArgs[goal.getAppNumArgs-2]! heads
  let hd := p.getAppFn.constName?.getD .anonymous
  if hd == ``SetMonad.bind || hd == ``MonadLib.bind then
    let src ← exposeHead p.getAppArgs[p.getAppNumArgs-2]! heads
    let op := src.getAppFn.constName?.getD .anonymous
    if op == ``test then evalTactic (← `(tactic| apply Hoare_assume_bind <;> intro))
    else if op == ``any then evalTactic (← `(tactic| apply Hoare_any_bind <;> intro))
    else if op == ``choice then evalTactic (← `(tactic| (rw [set_ext (bind_choice_equiv _ _ _)]; try ($recur:tactic))))
    else if op == ``SetMonad.bind || op == ``MonadLib.bind then
      evalTactic (← `(tactic| (rw [set_ext (bind_assoc _ _ _ _ _ _)]; try ($recur:tactic))))
    else if op == ``SetMonad.ret || op == ``MonadLib.ret then
      evalTactic (← `(tactic| rw [set_ext (bind_ret_l _ _ _ _)]))
    else throwError "unsupported set bind source"
  else if hd == ``choice then evalTactic (← `(tactic| apply Hoare_choice))
  else if hd == ``SetMonad.ret || hd == ``MonadLib.ret then evalTactic (← `(tactic| apply Hoare_ret))
  else if hd == ``Sets.empty then evalTactic (← `(tactic| apply Hoare_empty))
  else if let some matcher ← matchMatcherApp? p then
    let some discr := matcher.discrs[0]? | throwError "expected a match discriminant"
    let discr ← Term.exprToSyntax discr
    if recursiveAuto then
      evalTactic (← `(tactic| cases ($discr) <;> (try simp only) <;> try ($recur:tactic)))
    else
      evalTactic (← `(tactic| cases ($discr) <;> (try simp only) <;> ($recur:tactic)))
  else throwError "unsupported set program"

elab_rules : tactic
  | `(tactic| set_hoare_step) => runHoareStep false
  | `(tactic| set_hoare_auto_step) => runHoareStep true

scoped macro "hoare_step" : tactic => `(tactic| (set_hoare_step <;> try first | assumption | trivial | solve_by_elim))
scoped macro "hoare_auto" : tactic =>
  `(tactic| (set_hoare_auto_step <;> repeat' first | set_hoare_auto_step | assumption | trivial | solve_by_elim))
end MonadLib.SetMonad
