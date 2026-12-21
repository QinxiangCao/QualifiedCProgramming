(**
  Public entry point for reusable predicate definitions.

  [ArrayPred] exports the existing element-parametric array families. The SLL,
  DLL, and BST files export Rules-derived module types. Program-specific code
  instantiates them with one Rules bundle and field projections derived from a
  separate program [CEnv].
*)
From SimpleC.SL.PredModule Require Export
  PredRulesSig ArrayPred SllPred DllPred BstPred.

(**
  Compatibility aliases for the current bundled rules constructors. The
  [*CStoreRules*] modules contain only the base logic, builtin C notation, and scalar
  stores; [*CRules*] additionally derives the standard array/map/string
  predicate families from that same base.
*)
From SimpleC.SL Require Export SeparationLogic.

(**
  This entry point intentionally exports signatures and generic definitions
  only.  A shape predicate such as SLL/DLL/BST must be instantiated by the
  schema that owns its concrete field-address projections; there is no
  layout-independent default instance.
*)
