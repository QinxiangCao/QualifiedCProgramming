import AUXLib.Compatibility.OrdersFacts

/-! Coq Structures.OrdersTac: the order/iorder dependency used by KEY_SIG.
The finite constraint graph stores kernel-checked proofs of transitive paths. -/

namespace AUXLib.CoqOrders.OrderAutomation
open Lean Meta Elab Tactic

private structure Edge where
  strict : Bool
  proof : Expr

private structure Graph where
  vertices : Array Expr := #[]
  edges : Array (Nat × Nat × Edge) := #[]
  disequalities : Array (Nat × Nat × Expr) := #[]

private def vertex (g : Graph) (x : Expr) : MetaM (Graph × Nat) := do
  for i in [:g.vertices.size] do
    if ← isDefEq x g.vertices[i]! then return (g, i)
  return ({g with vertices := g.vertices.push x}, g.vertices.size)

private def law (name : Name) (args : Array Expr) : MetaM Expr := mkAppM name args

private def cleanSpine : Expr → Expr
  | .mdata _ e => cleanSpine e
  | .app f a => .app (cleanSpine f) a
  | e => e

private def atomCore (order carrier type : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  let type := (cleanSpine type).headBeta
  let args := type.getAppArgs
  if args.size < 2 then return none
  let x := args[args.size - 2]!
  let y := args[args.size - 1]!
  unless ← isDefEq (← inferType x) carrier do return none
  unless ← isDefEq (← inferType y) carrier do return none
  let rel := mkAppN type.getAppFn (args.extract 0 (args.size - 2))
  for (name, tag) in [( ``OrderedTypeFull.le, 0), (``OrderedTypeFull.lt, 1), (``OrderedTypeFull.eq, 2)] do
    if ← isDefEq rel (← mkAppM name #[order]) then return some (tag, x, y)
  return none

private def atom (order carrier type : Expr) : MetaM (Option (Nat × Expr × Expr)) := do
  if let some result ← atomCore order carrier type then return some result
  atomCore order carrier (← withReducible (whnf type))

private def addHyp (order carrier proof : Expr) (g : Graph) : MetaM Graph := do
  let type ← instantiateMVars (← inferType proof)
  let negated ← matchNot? type
  let (negative, body) := match negated with
    | some body => (true, body)
    | none => (false, type)
  let some (tag, x, y) ← atom order carrier body | return g
  let (g, i) ← vertex g x
  let (g, j) ← vertex g y
  if tag == 2 then
    if negative then return {g with disequalities := g.disequalities.push (i, j, proof)}
    let eqLe ← law ``OrderedTypeFullFacts.eq_is_le_ge #[order, x, y]
    let pair ← mkAppM ``Iff.mp #[eqLe, proof]
    let p ← mkAppM ``And.left #[pair]
    let q ← mkAppM ``And.right #[pair]
    return {g with edges := g.edges.push (i, j, ⟨false, p⟩) |>.push (j, i, ⟨false, q⟩)}
  if negative then
    let name := if tag == 0 then ``OrderedTypeFullFacts.lt_not_ge_iff else ``OrderedTypeFullFacts.le_not_gt_iff
    let iffProof ← law name #[order, y, x]
    let p ← mkAppM ``Iff.mpr #[iffProof, proof]
    return {g with edges := g.edges.push (j, i, ⟨tag == 0, p⟩)}
  return {g with edges := g.edges.push (i, j, ⟨tag == 1, proof⟩)}

private def closeGraph (goal : MVarId) (order : Expr) : MetaM Unit := goal.withContext do
  if ← goal.contradictionCore {} then return
  let carrier ← mkAppM ``OrderedTypeFull.t #[order]
  let mut graph : Graph := {}
  for decl in ← getLCtx do
    unless decl.isImplementationDetail || decl.isAuxDecl do
      if ← isProp decl.type then graph ← addHyp order carrier decl.toExpr graph
  let size := graph.vertices.size
  let mut paths : Array (Option Edge) := Array.replicate (size * size) none
  for (i, j, edge) in graph.edges do
    let previous := paths[i * size + j]!
    if previous.isNone || edge.strict then paths := paths.set! (i * size + j) (some edge)
  for i in [:size] do
    if paths[i * size + i]!.isNone then
      let p ← law ``OrderedTypeFullFacts.le_refl #[order, graph.vertices[i]!]
      paths := paths.set! (i * size + i) (some ⟨false, p⟩)
  -- Finite closure carries one checked proof per edge; a strict path dominates a weak path.
  for k in [:size] do
    for i in [:size] do
      if let some ik := paths[i * size + k]! then
        for j in [:size] do
          if let some kj := paths[k * size + j]! then
            let strict := ik.strict || kj.strict
            if paths[i * size + j]!.isNone || (strict && !(paths[i * size + j]!).any (·.strict)) then
              let name := match ik.strict, kj.strict with
                | false, false => ``OrderedTypeFullFacts.le_trans
                | false, true => ``OrderedTypeFullFacts.le_lt_trans
                | true, false => ``OrderedTypeFullFacts.lt_le_trans
                | true, true => ``OrderedTypeFullFacts.lt_trans
              let proof ← law name #[order, graph.vertices[i]!, graph.vertices[k]!, graph.vertices[j]!, ik.proof, kj.proof]
              paths := paths.set! (i * size + j) (some ⟨strict, proof⟩)
  for i in [:size] do
    if let some edge := paths[i * size + i]! then
      if edge.strict then
        goal.assign (← law ``OrderedTypeFullFacts.lt_irrefl #[order, graph.vertices[i]!, edge.proof])
        return
  for (i, j, hne) in graph.disequalities do
    if let some ij := paths[i * size + j]! then
      if let some ji := paths[j * size + i]! then
        let pair ← mkAppM ``And.intro #[ij.proof, ji.proof]
        let eqLe ← law ``OrderedTypeFullFacts.eq_is_le_ge #[order, graph.vertices[i]!, graph.vertices[j]!]
        let heq ← mkAppM ``Iff.mpr #[eqLe, pair]
        goal.assign (mkApp hne heq)
        return
  throwError "order: no contradiction found in recognized order constraints"

private partial def closeBranches (goal : MVarId) (order : Expr) : MetaM Unit := goal.withContext do
  if ← goal.contradictionCore {} then return
  for decl in ← getLCtx do
    unless decl.isImplementationDetail || decl.isAuxDecl do
      let type ← withReducible (whnf decl.type)
      if type.isAppOf ``And || type.isAppOf ``Or || type.isAppOf ``Exists then
        let branches ← goal.cases decl.fvarId
        for branch in branches do closeBranches branch.mvarId order
        return
  closeGraph goal order

elab "aux_order_close " order:term : tactic => withMainContext do
  let order ← Term.elabTerm order none
  closeBranches (← getMainGoal) order
  replaceMainGoal []

end AUXLib.CoqOrders.OrderAutomation

open Lean in
macro "ordered_type_order " order:term : tactic =>
  `(tactic| focus (
    classical
    intros
    try simp only [AUXLib.CoqOrders.OrderedTypeFullFacts.compare_eq_iff $order,
      AUXLib.CoqOrders.OrderedTypeFullFacts.compare_lt_iff $order,
      AUXLib.CoqOrders.OrderedTypeFullFacts.compare_gt_iff $order] at *
    all_goals (
      apply Classical.byContradiction
      intro order_neg
      try simp only [iff_def, Decidable.imp_iff_not_or,
        Decidable.not_and_iff_not_or_not, not_or, Decidable.not_not] at *
      all_goals aux_order_close $order)))

macro "ordered_type_iorder " order:term : tactic => `(tactic| ordered_type_order $order)
