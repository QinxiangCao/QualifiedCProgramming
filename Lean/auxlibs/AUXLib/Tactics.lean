import Lean.Elab.Tactic

open Lean Meta Elab Tactic

elab "prep_from " h:ident : tactic => withMainContext do
  let hyp <- getFVarId h
  let .forallE _ premise result _ <- whnf (← hyp.getType)
    | throwError "prep_from expects an implication hypothesis"
  if result.hasLooseBVars then
    throwError "prep_from expects a nondependent implication"
  let goal ← getMainGoal
  let obligation ← mkFreshExprSyntheticOpaqueMVar premise (← goal.getTag)
  let updated ← goal.replace hyp (mkApp (mkFVar hyp) obligation)
  replaceMainGoal [obligation.mvarId!, updated.mvarId]


/-
N-ary helper behavior follows the source Iris-derived helpers; Lean uses typed
callbacks instead of an Ltac1/Ltac2 bridge.
The Iris-derived helpers below are distributed under the BSD-3-Clause license.
Copyright: Iris developers and contributors

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:
    * Redistributions of source code must retain the above copyright
      notice, this list of conditions and the following disclaimer.
    * Redistributions in binary form must reproduce the above copyright
      notice, this list of conditions and the following disclaimer in the
      documentation and/or other materials provided with the distribution.
    * Neither the name of the copyright holder nor the names of its contributors
      may be used to endorse or promote products derived from this software
      without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
-/

namespace AUXLib.Tactics

/-- Ltac1/Ltac2 marshaling has no counterpart for Lean's already typed lists. -/
def of_ltac1_list {α : Type} (xs : List α) : List α := xs

/-- Execute each callback on every branch it created, preserving outside goals. -/
def ltac1_list_iter {α : Type} (tac : α → TacticM Unit) (xs : List α) : TacticM Unit :=
  focus do
    for x in of_ltac1_list xs do
      let goals ← getGoals
      let mut next := []
      for g in goals do
        unless ← g.isAssigned do
          setGoals [g]
          withMainContext (tac x)
          next := next ++ (← getGoals)
      setGoals next

def ltac1_list_rev_iter {α : Type} (tac : α → TacticM Unit) (xs : List α) : TacticM Unit :=
  ltac1_list_iter tac xs.reverse

def with_ltac1_nil {α : Type} (tac : List α → TacticM Unit) : TacticM Unit := tac []

private def headType (e : Expr) : MetaM Expr := do
  return (← instantiateMVars e).consumeMData

private partial def splitAnd (g : MVarId) (repeatSplit : Bool) : MetaM (List MVarId) :=
  g.withContext do
    unless (← headType (← g.getType)).isAppOfArity ``And 2 do
      if repeatSplit then return [g] else throwError "split_and expects a syntactic conjunction"
    let gs ← g.apply (mkConst ``And.intro)
    if repeatSplit then return (← gs.mapM (fun g => splitAnd g true)).flatten
    return gs

/-- Recursively destruct a syntactic conjunction, clearing True when possible. -/
partial def destruct_and_go (g : MVarId) (h : FVarId) : MetaM (MVarId × Bool) :=
  g.withContext do
    let saved ← saveState
    try
      let ty ← headType (← h.getType)
      if ty.isConstOf ``True then return (← g.clear h, true)
      unless ty.isAppOfArity ``And 2 do return (g, false)
      let gs ← g.cases h
      let some sg := gs[0]? | throwError "unexpected conjunction elimination"
      let mut goal := sg.mvarId
      for f in sg.fields do
        let (next, _) ← destruct_and_go goal f.fvarId!
        goal := next
      return (goal, true)
    catch _ =>
      restoreState saved
      return (g, false)

private partial def destructOr (g : MVarId) (h : FVarId) : MetaM (List MVarId × Bool) :=
  g.withContext do
    let ty ← headType (← h.getType)
    if ty.isConstOf ``False then
      return ((← g.cases h).toList.map (·.mvarId), true)
    unless ty.isAppOfArity ``Or 2 do return ([g], false)
    let name := (← h.getDecl).userName
    let gs ← g.cases h
    let mut result := []
    for sg in gs do
      let some f := sg.fields[0]? | throwError "unexpected disjunction elimination"
      let goal ← sg.mvarId.rename f.fvarId! name
      let (next, _) ← destructOr goal f.fvarId!
      result := result ++ next
    return (result, true)

private partial def destructAll (g : MVarId) (disjunction : Bool) : MetaM (List MVarId × Bool) :=
  g.withContext do
    for d in (← getLCtx).decls.toArray.reverse do
      if let some d := d then
        unless d.isImplementationDetail do
          let (gs, changed) ← if disjunction then destructOr g d.fvarId else do
            let (next, changed) ← destruct_and_go g d.fvarId
            pure ([next], changed)
          if changed then
            let results ← gs.mapM (fun next => destructAll next disjunction)
            return (results.flatMap (·.1), true)
    return ([g], false)

private def runDestruct (disjunction strict : Bool) (name? : Option (TSyntax `ident)) : TacticM Unit := do
  let saved ← saveState
  try
    withMainContext do
      let mut g ← getMainGoal
      let (gs, changed) ← match name? with
        | none => destructAll g disjunction
        | some name => do
          let mut h ← getFVarId name
          if strict then
            g ← g.changeLocalDecl h (← whnf (← h.getType))
            h := (← g.withContext <| getLocalDeclFromUserName name.getId).fvarId
          if disjunction then destructOr g h else do
            let (next, changed) ← destruct_and_go g h
            pure ([next], changed)
      if strict && !changed then throwError "destruct tactic made no progress"
      replaceMainGoal gs
  catch e => restoreState saved; throw e

private partial def matchDiscriminant? (e : Expr) : MetaM (Option Expr) := do
  let e ← headType e
  if let some m ← matchMatcherApp? e (alsoCasesOn := true) then
    for d in m.discrs do
      unless d.hasLooseBVars do return some d
  match e with
  | .app f a =>
    if let some d ← matchDiscriminant? f then return some d
    matchDiscriminant? a
  | .lam _ ty b _ | .forallE _ ty b _ =>
    if let some d ← matchDiscriminant? ty then return some d
    matchDiscriminant? b
  | .letE _ ty v b _ =>
    if let some d ← matchDiscriminant? ty then return some d
    if let some d ← matchDiscriminant? v then return some d
    matchDiscriminant? b
  | .proj _ _ b => matchDiscriminant? b
  | _ => return none

private def caseMatch (eqName : Name) : TacticM Unit := focus <| withMainContext do
  let g ← getMainGoal
  let mut discr? := none
  let mut hyps := #[]
  for d in (← getLCtx).decls.toArray.reverse do
    if let some d := d then
      unless d.isImplementationDetail do
        hyps := hyps.push d.fvarId
        if discr?.isNone then discr? ← matchDiscriminant? d.type
  if discr?.isNone then discr? ← matchDiscriminant? (← g.getType)
  let some discr := discr? | throwError "case_match found no match discriminant"
  let (_, vars, goal) ← g.generalizeHyp #[{ expr := discr, hName? := some eqName }] hyps
  let some v := vars[0]? | throwError "case_match could not generalize the discriminant"
  let mut result := []
  let branches ← goal.cases v
  -- Rocq bool/option/sumbool constructor orders differ from their Lean mappings.
  let branches := if branches.size == 2 && branches[0]?.any (fun b => b.ctorName == ``Bool.false ||
      b.ctorName == ``Option.none || b.ctorName == ``Decidable.isFalse)
    then branches.reverse else branches
  for sg in branches do
    let mut g := sg.mvarId
    let ctx ← Simp.mkContext { failIfUnchanged := false }
    let ids ← g.withContext do
      return (← getLCtx).getFVarIds
    for id in ids do
      g ← g.withContext do
        let (ty, _) ← dsimp (← id.getType) ctx
        g.replaceLocalDeclDefEq id ty
    g ← g.withContext do
      let (ty, _) ← dsimp (← g.getType) ctx
      g.replaceTargetDefEq ty
    result := result ++ [g]
  -- Compute constructor matches without closing True/False/reflexive branches:
  -- Coq's destruct leaves those branches to the caller.
  replaceMainGoal result

elab "split_and" : tactic => withMainContext do
  replaceMainGoal (← splitAnd (← getMainGoal) false)
elab "split_and?" : tactic => withMainContext do
  replaceMainGoal (← splitAnd (← getMainGoal) true)
elab "split_and!" : tactic => withMainContext do
  let g ← getMainGoal
  let g ← g.change (← whnf (← g.getType))
  let gs ← splitAnd g false
  replaceMainGoal ((← gs.mapM (fun g => splitAnd g true)).flatten)

elab "destruct_and_go " h:ident : tactic => runDestruct false false (some h)
elab "destruct_and?" h:(colGt ident)? : tactic => runDestruct false false h
elab "destruct_and!" h:(colGt ident)? : tactic => runDestruct false true h
elab "destruct_or?" h:(colGt ident)? : tactic => runDestruct true false h
elab "destruct_or!" h:(colGt ident)? : tactic => runDestruct true true h
elab "case_match" : tactic => do caseMatch (← mkFreshUserName `H)
elab "case_match" "eqn" ":" h:ident : tactic => caseMatch h.getId

end AUXLib.Tactics
