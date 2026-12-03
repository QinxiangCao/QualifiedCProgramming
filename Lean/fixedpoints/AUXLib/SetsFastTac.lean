import SetsClass.SetsClass
import SetsClass.SetProd
import Lean.Elab.Tactic
import Lean.Meta.Transform

namespace AUXLib.SetsFastTac
open Lean Meta Elab Tactic

-- A closed list is important here: ordinary simp/unfold extensions (and
-- definitions supplied by clients) must not change the normal forms.
private def fastDelta : NameSet := [
  ``Sets.full, ``Sets.empty, ``Sets.prop_inj, ``Sets.complement, ``Sets.intersect, ``Sets.union,
  ``Sets.indexed_intersect, ``Sets.indexed_union, ``Sets.equiv, ``Sets.included,
  ``Sets.general_intersect, ``Sets.general_union, ``Sets.Taux, ``Sets.Qaux, ``Sets.Paux,
  ``Sets.conj_aux, ``Sets.imply_aux, ``Sets.forall_aux, ``Sets.exists_aux,
  ``Sets.test1, ``Sets.lift1, ``Sets.filter1,
  ``SetsEle.In, ``SetsEle.In_aux, ``SetsEle.lift_In_aux,
  ``Rels.concat, ``Rels.concat_aux, ``Rels.id, ``Rels.id_aux, ``Rels.test, ``Rels.app, ``Rels.nil,
  ``Prop_PRE_RELS, ``lift_PRE_RELS, ``Derived_RELS, ``Prop_PRE_RELS_ID, ``lift_PRE_RELS_ID,
  ``Derived_RELS_ID, ``Derived_RELS_TEST, ``ListConn.list_ACC, ``ListConn.list_ACC_Nil,
  ``NatFuncConn.natfunc_ACC, ``NatFuncConn.natfunc_ACC_Nil, ``NatFuncConn.natfunc_app,
  ``StreamConn.stream_ACC, ``StreamConn.stream_ACC_Nil, ``StreamConn.stream_app,
  ``Sets.Prop_SETS, ``Sets.lift_SETS, ``Prop_PRE_SETS_ELE, ``lift_PRE_SETS_ELE, ``Derived_SETS_ELE,
  ``SetProd.prod, ``SetProd.liftL, ``SetProd.liftR, ``SetProd.Prop_SETS_PROD, ``SetProd.lift_SETS_PROD,
  -- The Lean dictionary defaults are aliases of the listed source instances.
  `Sets.propSetsDefault, `Sets.propSetsDefaultIndex, `Sets.propSetsDefaultAux, `Sets.liftSetsDefault
].foldl (init := {}) (·.insert ·)

private def fastReduce (e : Expr) (singleton : Bool) : MetaM Expr := withFreshCache do
  let env ← getEnv
  let allow := fun (n : Name) =>
    let user := privateToUserName n
    fastDelta.contains user || (singleton && n == ``Sets.singleton) ||
      -- A source projection is spelled as a wrapper and a dictionary field
      -- in Lean. Explicitly expand only the fields selected by that wrapper.
      (user matches .str (.str _ _) _) &&
      fastDelta.contains (user.getPrefix.getPrefix ++ .mkSimple user.getString!) &&
      (env.getProjectionFnInfo? user).isSome
  withConfig (fun c => { c with zetaDelta := false }) <|
    withCanUnfoldPred (fun _ info => pure (allow info.name)) <|
      Meta.transform (← instantiateMVars e) (pre := fun node => do
        let reduced ← whnf node
        return if reduced == node then .continue else .visit reduced)

elab "sets_unfold_fast_term " t:term:max : term <= expected => do
  fastReduce (← Term.elabTerm t expected) false

elab "sets_unfold_fast_term_with_singleton " t:term:max : term <= expected => do
  fastReduce (← Term.elabTerm t expected) true

elab "sets_unfold_fast" : tactic => withMainContext do
  let goal ← getMainGoal
  replaceMainGoal [← goal.replaceTargetDefEq (← fastReduce (← goal.getType) true)]

elab "sets_unfold_fast_in " h:ident : tactic => withMainContext do
  let hyp ← getFVarId h
  let goal ← getMainGoal
  replaceMainGoal [← goal.replaceLocalDeclDefEq hyp (← fastReduce (← hyp.getType) true)]

macro_rules
  | `(tactic| sets_unfold) => `(tactic| sets_unfold_fast)
  | `(tactic| sets_unfold at $h:ident) => `(tactic| sets_unfold_fast_in $h)
macro "sets_unfold" " in " h:ident : tactic => `(tactic| sets_unfold_fast_in $h)

end AUXLib.SetsFastTac
