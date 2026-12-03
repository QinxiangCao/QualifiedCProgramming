import SetsClass.SetsClass
import Lean.Elab.Tactic.SolveByElim

private def graphDestructEquality (x y : Lean.TSyntax `term) : Lean.Elab.Tactic.TacticM Unit := do
  let eqName <- Lean.mkFreshUserName `eq_
  let eqId := Lean.mkIdent eqName
  Lean.Elab.Tactic.evalTactic (← `(tactic|
    classical
    by_cases $eqId:ident : $x = $y <;>
      (try subst_vars; try solve_by_elim (config := { maxDepth := 5 })
        [And.intro, Or.inl, Or.inr, True.intro])))

elab "destruct_equality_impl" x:term:max y:term:max : tactic => graphDestructEquality x y
elab "destruct_equality" x:term:max y:term:max : tactic => graphDestructEquality x y
