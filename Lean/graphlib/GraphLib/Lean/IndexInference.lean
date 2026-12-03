import Lean

namespace GraphLib.LeanSupport

open Lean Meta Elab Term

/-- Opt-in for graph classes whose implicit representation index can be inferred
from a matching instance once the graph, vertex and edge carriers are known. -/
initialize indexInferenceClass : TagAttribute ←
  registerTagAttribute `graph_infer_index "Infer a graph representation index from a matching instance"

private def completeGraphIndices (value : Expr) : TermElabM Unit := do
  -- Later dictionaries can determine earlier indices (Tree determines Path).
  for mvar in (← getMVars value).reverse do
    unless ← mvar.isAssigned do
      mvar.withContext do
        let ty ← instantiateMVars (← mvar.getType)
        let .const name _ := ty.getAppFn | return
        unless indexInferenceClass.hasTag (← getEnv) name do return
        let args := ty.getAppArgs
        unless args.size ≥ 6 && (args.toList.take 3).all (! ·.hasExprMVar) do return
        unless args[5]!.hasExprMVar do return
        let saved ← saveState
        try
          -- Normal synthesis freezes input metavariables. With fixed graph carriers,
          -- match the index too, checking the complete type before committing.
          let some result ← withAssignableSyntheticOpaque <|
              SynthInstance.main ty (synthInstance.maxSize.get (← getOptions))
            | failure
          let (_, _, proof) ← openAbstractMVarsResult result
          unless ← withAssignableSyntheticOpaque <| isDefEq ty (← inferType proof) do failure
          mvar.assign proof
        catch _ => saved.restore

@[term_elab app] def elabGraphApplication : TermElab := fun stx expected => do
  let fn := stx[0]
  unless fn.isIdent do throwUnsupportedSyntax
  if (← getLCtx).findFromUserName? fn.getId |>.isSome then throwUnsupportedSyntax
  let resolved ← resolveGlobalName fn.getId (enableLog := false)
  unless resolved.length == 1 && resolved.all (fun (name, fields) =>
      (`GraphLib).isPrefixOf name && fields.isEmpty) do throwUnsupportedSyntax
  let value ← elabApp stx expected
  if value.hasExprMVar then completeGraphIndices value
  return value

end GraphLib.LeanSupport
