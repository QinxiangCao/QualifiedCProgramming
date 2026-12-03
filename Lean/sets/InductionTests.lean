import SetsClass.SetsClass

universe u

-- Each fixture preserves the proof variable and local-declaration order.
elab "closure_hypothesis_shapes " h:ident body:tacticSeq : tactic => do
  let initial <- Lean.Elab.Tactic.saveState
  for shape in ["plain", "outer", "head", "spine", "beta", "let", "combined"] do
    initial.restore
    let fvar <- Lean.Elab.Tactic.getFVarId h
    Lean.Elab.Tactic.liftMetaTactic fun goal => goal.withContext do
      let type := (← fvar.getDecl).type
      let tag := Lean.KVMap.empty.insert `closure_hypothesis_test true
      let wrapped := match shape with
        | "outer" => Lean.mkMData tag type
        | "head" => Lean.mkAppN (Lean.mkMData tag type.getAppFn) type.getAppArgs
        | "spine" => match type with
          | .app fn arg => .app (Lean.mkMData tag fn) arg
          | _ => type
        | "beta" => .app (.lam `p (.sort .zero) (.bvar 0) .default) type
        | "let" => .letE `p (.sort .zero) type (.bvar 0) false
        | "combined" => Lean.mkMData tag
            (Lean.mkAppN (Lean.mkMData tag type.getAppFn) type.getAppArgs)
        | _ => type
      unless (← Lean.Meta.isDefEq type wrapped) do throwError "invalid hypothesis fixture"
      let context := (← Lean.getLCtx).modifyLocalDecl fvar (fun decl => decl.setType wrapped)
      let next <- Lean.Meta.mkFreshExprMVarAt context (← Lean.Meta.getLocalInstances)
        (← goal.getType) .syntheticOpaque (← goal.getTag)
      goal.assign next
      return [next.mvarId!]
    try
      Lean.Elab.Tactic.evalTactic body
      unless (← Lean.Elab.Tactic.getGoals).isEmpty do
        throwError "script did not close every goal"
    catch ex => throwError "closure hypothesis {shape}: {ex.toMessageData}"

elab "closure_goal_count " n:num : tactic => do
  let goals <- Lean.Elab.Tactic.getGoals
  unless goals.length == n.getNat do
    throwError "expected {n.getNat} goals, got {goals.length}"

private def partialAlias {A : Type u} (R : A -> A -> Prop) := clos_refl_trans R

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : clos_refl_trans R x y) (hx : P x) : P y := by
  closure_hypothesis_shapes h
    induction_1n h <;> grind

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : clos_refl_trans R x y) (hx : P x) : P y := by
  closure_hypothesis_shapes h
    induction_n1 h <;> grind

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : partialAlias R x y) (hx : P x) : P y := by
  closure_hypothesis_shapes h
    induction_1n h <;> grind

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : partialAlias R x y) (hx : P x) : P y := by
  closure_hypothesis_shapes h
    induction_n1 h <;> grind

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : clos_refl_trans R x y) (hx : P x) : P y := by
  let alias := partialAlias R
  have h' : alias x y := h
  closure_hypothesis_shapes h'
    induction_1n h' <;> grind

example {A : Type u} (R : A -> A -> Prop) (P : A -> Prop)
    (step : ∀ x y, R x y -> P x -> P y) (x y : A)
    (h : clos_refl_trans R x y) (hx : P x) : P y := by
  let alias := partialAlias R
  have h' : alias x y := h
  closure_hypothesis_shapes h'
    induction_n1 h' <;> grind

example {A : Type u} (R : A -> A -> Prop) (x y : A)
    (h : clos_refl_trans R x y) : True ∧ True := by
  constructor
  induction_1n h
  closure_goal_count 3
  all_goals trivial

example {A : Type u} (R : A -> A -> Prop) (x y : A)
    (h : clos_refl_trans R x y) : True ∧ True := by
  constructor
  induction_n1 h
  closure_goal_count 3
  all_goals trivial

-- The original tail goals must retain both their order and their binders.
example {A : Type u} (R : A -> A -> Prop) (x y : A)
    (h : partialAlias R x y) : True ∧ (∀ n : Nat, n = n) ∧ 2 = 2 := by
  closure_hypothesis_shapes h
    refine And.intro ?_ (And.intro ?_ ?_)
    induction_1n h
    closure_goal_count 4
    · trivial
    · trivial
    · guard_target =ₛ ∀ n : Nat, n = n
      intro n
      rfl
    · guard_target =ₛ 2 = 2
      rfl

example {A : Type u} (R : A -> A -> Prop) (x y : A)
    (h : partialAlias R x y) : True ∧ (∀ n : Nat, n = n) ∧ 2 = 2 := by
  closure_hypothesis_shapes h
    refine And.intro ?_ (And.intro ?_ ?_)
    induction_n1 h
    closure_goal_count 4
    · trivial
    · trivial
    · guard_target =ₛ ∀ n : Nat, n = n
      intro n
      rfl
    · guard_target =ₛ 2 = 2
      rfl

private opaque opaqueRelation (x y : Nat) : Prop := x = y
private opaque opaqueClosure (R : Nat -> Nat -> Prop) (x y : Nat) : Prop :=
  clos_refl_trans R x y

example (x y : Nat) (h : clos_refl_trans opaqueRelation x y) : True := by
  induction_1n h
  case hrefl a => trivial
  case hstep a b c hab hbc ih =>
    guard_hyp hab :ₛ opaqueRelation a b
    guard_hyp hbc : clos_refl_trans opaqueRelation b c
    trivial

example (x y : Nat) (h : clos_refl_trans opaqueRelation x y) : True := by
  induction_n1 h
  case hrefl a => trivial
  case hstep a b c hab hbc ih =>
    guard_hyp hab : clos_refl_trans opaqueRelation a b
    guard_hyp hbc :ₛ opaqueRelation b c
    trivial

example (P : Prop) (h : P) : True ∧ (∀ n : Nat, n = n) := by
  closure_hypothesis_shapes h
    constructor
    fail_if_success induction_1n h
    fail_if_success induction_n1 h
    closure_goal_count 2
    · trivial
    · guard_target =ₛ ∀ n : Nat, n = n
      intro n
      rfl

example (R : Nat -> Nat -> Prop) (x y : Nat) (h : opaqueClosure R x y) : True := by
  closure_hypothesis_shapes h
    fail_if_success induction_1n h
    fail_if_success induction_n1 h
    trivial

#print axioms clos_refl_trans_induction_1n
#print axioms clos_refl_trans_induction_n1
