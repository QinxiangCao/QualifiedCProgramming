import AUXLib.Bool
import AUXLib.EqDec
import Lean.Elab.Tactic

namespace AUXLib

abbrev vec := CoqVector.t
@[match_pattern] abbrev vnil {A : Type u} : vec A 0 := .nil
@[match_pattern] abbrev vcons {A : Type u} (x : A) {n} (xs : vec A n) :=
  CoqVector.t.cons x xs
abbrev vapp := @CoqVector.append
abbrev vmap := @CoqVector.map
abbrev vec_0_inv := @CoqVector.case0
abbrev vec_rect2 := @CoqVector.rect2
abbrev vcons_inj := @CoqVector.cons_inj

namespace VectorScope
scoped notation: max v "[@" p "]" => CoqVector.nth v p
scoped infixr:60 " ::: " => vcons
scoped infixr:60 " +++ " => vapp
scoped notation "(" ":::" ")" => vcons
scoped notation "(" x " :::.)" => vcons x
scoped notation "(.::: " xs ")" => (fun x => vcons x xs)
scoped notation "(+++)" => vapp
scoped notation "(" xs " +++.)" => vapp xs
scoped notation "(.+++ " ys ")" => (fun xs => vapp xs ys)
scoped syntax "[#" sepBy(term, ";") "]" : term
macro_rules
  | `([# $xs;*]) => do
      let mut result : Lean.TSyntax `term ← `(vnil)
      for x in xs.getElems.reverse do
        result ← `(vcons $x $result)
      return result
end VectorScope

def vec_S_inv {A : Type u} {n} (P : vec A (n + 1) → Sort v)
    (Hcons : ∀ x xs, P (vcons x xs)) (xs : vec A (n + 1)) : P xs :=
  CoqVector.caseS P Hcons xs

theorem vcons_inj_1 {A : Type u} {n} (x y : A) (v w : vec A n) :
    vcons x v = vcons y w → x = y := fun h => (vcons_inj h).1

theorem vcons_inj_2 {A : Type u} {n} (x y : A) (v w : vec A n) :
    vcons x v = vcons y w → v = w := fun h => (vcons_inj h).2

instance vec_eqdec {A : Type u} [dec : EqDec A] {n} : EqDec (vec A n) :=
  vector_eqdec

theorem In_vnil {A : Type u} (x : A) : CoqVector.In x vnil → False := by
  intro h; cases h

theorem In_vcons_inv {A : Type u} {n} (a : A) (v : vec A n) (x : A) :
    CoqVector.In x (vcons a v) → x = a ∨ CoqVector.In x v := by
  intro h
  cases h with
  | In_cons_hd => exact Or.inl rfl
  | In_cons_tl _ _ ht => exact Or.inr ht

def vexistsb {A : Type u} (f : A → Bool) : ∀ {n}, vec A n → Bool
  | _, .nil => false
  | _, .cons a l => f a || vexistsb f l

def vforallb {A : Type u} (f : A → Bool) : ∀ {n}, vec A n → Bool
  | _, .nil => true
  | _, .cons a l => f a && vforallb f l

def find {A : Type u} (f : A → Bool) : ∀ {n}, vec A n → Option A
  | _, .nil => none
  | _, .cons a l => if f a then some a else find f l

theorem vexistsb_exists {A : Type u} (f : A → Bool) {n} (l : vec A n) :
    vexistsb f l = true ↔ ∃ x, CoqVector.In x l ∧ f x = true := by
  induction l with
  | nil => simp only [vexistsb, Bool.false_eq_true, false_iff]; rintro ⟨x, hx, _⟩; cases hx
  | cons a l ih =>
      simp only [vexistsb, Bool.or_eq_true, ih]
      constructor
      · rintro (ha | ⟨x, hx, hf⟩)
        · exact ⟨a, .In_cons_hd l, ha⟩
        · exact ⟨x, .In_cons_tl a l hx, hf⟩
      · rintro ⟨x, hx, hf⟩
        rcases In_vcons_inv a l x hx with he | ht
        · exact Or.inl (he ▸ hf)
        · exact Or.inr ⟨x, ht, hf⟩

theorem vforallb_forall {A : Type u} (f : A → Bool) {n} (l : vec A n) :
    vforallb f l = true ↔ ∀ x, CoqVector.In x l → f x = true := by
  induction l with
  | nil => simp only [vforallb, true_iff]; intro x hx; cases hx
  | cons a l ih =>
      simp only [vforallb, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨ha, ht⟩ x hx
        rcases In_vcons_inv a l x hx with he | hl
        · subst x; exact ha
        · exact ht x hl
      · intro h
        exact ⟨h a (.In_cons_hd l), fun x hx => h x (.In_cons_tl a l hx)⟩

private theorem vexistsb_cast {A : Type u} (f : A → Bool) {n m} (h : n = m)
    (l : vec A n) : vexistsb f (CoqVector.cast h l) = vexistsb f l := by cases h; rfl

private theorem vforallb_cast {A : Type u} (f : A → Bool) {n m} (h : n = m)
    (l : vec A n) : vforallb f (CoqVector.cast h l) = vforallb f l := by cases h; rfl

theorem vexistsb_app {A : Type u} (f : A → Bool) {n1} (l1 : vec A n1)
    {n2} (l2 : vec A n2) : vexistsb f (vapp l1 l2) = (vexistsb f l1 || vexistsb f l2) := by
  induction l1 with
  | nil => simp [vapp, CoqVector.append, vexistsb_cast, vexistsb]
  | cons a l ih => simp [vapp, CoqVector.append, vexistsb_cast, vexistsb, ih, Bool.or_assoc]

theorem vforallb_app {A : Type u} (f : A → Bool) {n1} (l1 : vec A n1)
    {n2} (l2 : vec A n2) : vforallb f (vapp l1 l2) = (vforallb f l1 && vforallb f l2) := by
  induction l1 with
  | nil => simp [vapp, CoqVector.append, vforallb_cast, vforallb]
  | cons a l ih => simp [vapp, CoqVector.append, vforallb_cast, vforallb, ih, Bool.and_assoc]

theorem find_some {A : Type u} (f : A → Bool) {n} (l : vec A n) (x : A) :
    find f l = some x → CoqVector.In x l ∧ f x = true := by
  induction l with
  | nil => simp [find]
  | cons a l ih =>
      intro h
      by_cases ha : f a = true
      · simp only [find, ha, ↓reduceIte, Option.some.injEq] at h
        subst x; exact ⟨.In_cons_hd l, ha⟩
      · simp only [find, ha] at h
        exact ⟨.In_cons_tl a l (ih h).1, (ih h).2⟩

theorem find_none {A : Type u} (f : A → Bool) {n} (l : vec A n) :
    find f l = none → ∀ x, CoqVector.In x l → f x = false := by
  induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
      intro h x hx
      by_cases ha : f a = true
      · simp [find, ha] at h
      · simp only [find, ha] at h
        rcases In_vcons_inv a l x hx with he | ht
        · subst x; exact Bool.eq_false_iff.mpr ha
        · exact ih h x ht

def nth_map {A : Type u} {B : Type v} (f : A → B) {n}
    (v : vec A n) (i : CoqFin.t n) : CoqVector.nth (vmap f v) i = f (CoqVector.nth v i) := by
  induction i with
  | F1 => cases v; rfl
  | FS i ih => cases v with | cons a xs => exact ih xs

def vforall {A : Type u} (P : A → Prop) : ∀ {n}, vec A n → Prop
  | _, .nil => True
  | _, .cons x xs => P x ∧ vforall P xs

def map_map {A : Type u} {B : Type v} {C : Type w} (f : A → B) (g : B → C)
    {n} (v : vec A n) : vmap g (vmap f v) = vmap (fun x => g (f x)) v := by
  induction v with
  | nil => rfl
  | cons x xs ih => exact congrArg (CoqVector.cons (g (f x))) ih

end AUXLib

open Lean Meta in
private partial def vecLengthHead (length : Expr) : MetaM Simp.Result := withIncRecDepth do
  let length ← whnf length
  unless length.isAppOfArity ``Nat.add 2 do
    return { expr := length }
  let left ← vecLengthHead length.getAppArgs[0]!
  let right := length.getAppArgs[1]!
  let expression := mkApp2 (mkConst ``Nat.add) left.expr right
  let congruence ← match left.proof? with
    | none => pure none
    | some h => withLocalDeclD `n (mkConst ``Nat) fun n => do
        let f ← mkLambdaFVars #[n] (mkApp2 (mkConst ``Nat.add) n right)
        return some (← mkAppM ``congrArg #[f, h])
  let result : Simp.Result := { expr := expression, proof? := congruence }
  -- Reproduce first-argument Nat.add reduction without changing public indices.
  let equality? ←
    if left.expr.rawNatLit? == some 0 then
      pure (some (← mkAppM ``Nat.zero_add #[right]))
    else if left.expr.rawNatLit? == some 1 then
      pure (some (← mkAppM ``Nat.one_add #[right]))
    else if let some k := left.expr.rawNatLit? then
      pure (some (← mkAppM ``Nat.succ_add #[mkNatLit (k - 1), right]))
    else if left.expr.isAppOfArity ``Nat.succ 1 then
      pure (some (← mkAppM ``Nat.succ_add #[left.expr.appArg!, right]))
    else pure none
  match equality? with
  | none => return result
  | some h =>
      let rhs := (← inferType h).getAppArgs[2]!
      let result ← result.mkEqTrans { expr := rhs, proof? := some h }
      result.mkEqTrans (← vecLengthHead rhs)

open Lean Meta Elab Tactic in
private partial def invVec (goal : MVarId) (v : FVarId) : MetaM MVarId :=
  goal.withContext do
    let ty ← whnf (← v.getType)
    unless ty.isAppOfArity ``AUXLib.CoqVector.t 2 do
      throwError "inv_vec expects an indexed vector"
    let length ← vecLengthHead ty.getAppArgs[1]!
    let n := length.expr
    let lemma ←
      if n.rawNatLit? == some 0 then pure ``AUXLib.vec_0_inv
      else if n.rawNatLit?.isSome || n.isAppOfArity ``Nat.succ 1 then pure ``AUXLib.vec_S_inv
      else throwError "inv_vec expects a zero or successor length: {n}"
    let isLocalDefinition := (← v.getDecl).isLet
    let (_, reverted) ← goal.revert #[v]
    let reverted ← if isLocalDefinition then reverted.withContext do
      -- Coq generalization forgets a local definition's value; Lean revert retains it.
      let .letE name type value body _ := (← instantiateMVars (← reverted.getType)).consumeMData
        | throwError "unexpected local vector definition"
      let target := mkForall name .default type body
      unless ← isTypeCorrect target do
        throwError "cannot generalize the local vector definition"
      let generalized ← mkFreshExprSyntheticOpaqueMVar target (← reverted.getTag)
      reverted.assign (mkApp generalized value)
      pure generalized.mvarId!
    else pure reverted
    let reverted ← match length.proof? with
      | none => pure reverted
      | some equality => do
        let eqArgs := (← inferType equality).getAppArgs
        let castElim ← mkConstWithFreshMVarLevels ``AUXLib.CoqVector.cast_elim
        let [next] ← reverted.apply
          (mkAppN castElim #[ty.getAppArgs[0]!, eqArgs[1]!, eqArgs[2]!, equality])
          | throwError "unexpected vector transport goals"
        pure next
    let [next] ← reverted.apply (← mkConstWithFreshMVarLevels lemma)
      | throwError "unexpected vector elimination goals"
    if lemma == ``AUXLib.vec_0_inv then return next
    -- Ltac's try encloses both introductions and recursive inversion.
    let saved ← saveState
    try
      let (vars, introduced) ← next.introNP 2
      let reduced ← invVec introduced vars[1]!
      let (_, result) ← reduced.revert #[vars[0]!]
      return result
    catch _ =>
      saved.restore
      return next

open Lean Meta Elab Tactic in
elab "inv_vec " v:term : tactic => withMainContext do
  let value := (← instantiateMVars (← Term.elabTerm v none)).consumeMData
  let goal ← getMainGoal
  let next ← if value.isFVar then invVec goal value.fvarId! else do
    let mut hyps := #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail || decl.isAuxDecl do
        hyps := hyps.push decl.fvarId
    let (_, vars, generalized) ← goal.generalizeHyp #[{ expr := value, xName? := some `v }] hyps
    invVec generalized vars[0]!
  let next ← next.withContext do
    let mut rules : SimpTheorems := {}
    for rule in [``AUXLib.CoqVector.cast_cast, ``AUXLib.CoqVector.cast_self,
        ``AUXLib.CoqVector.cast_cons] do
      rules ← rules.addConst rule
    let target ← instantiateMVars (← next.getType)
    let (result, _) ← Simp.main target (← Simp.mkContext (simpTheorems := #[rules]))
      (methods := { post := fun e => do
          if e.isAppOf ``AUXLib.CoqVector.cast then
            Simp.rewritePost false e
          else
            return .done { expr := e } })
    applySimpResultToTarget next target result
  replaceMainGoal [next]
