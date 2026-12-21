import SimpleC.SL.PredModule.SllPred32
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false
namespace SllPred32Tests
open AUXLib
open SimpleC.SL.PredModule
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion

theorem length_signature : (Rules : CStoreRules32Sig) → (Fields : SllFieldAddrSig) →
    (x : Int) → (l : List Int) →
    Rules.derivable1 (SllPredSig.sll (SllIntPtrCell Arch32 BigEndian Rules Fields) x l)
      (DerivedPredSig.store_align4_n Arch32 Rules (Zlength l * 2)) :=
  @SllPred32Sig.sll_length

theorem max_signature : (Rules : CStoreRules32Sig) → (Fields : SllFieldAddrSig) →
    (x : Int) → (l : List Int) →
    Rules.derivable1 (SllPredSig.sll (SllIntPtrCell Arch32 BigEndian Rules Fields) x l)
      (Rules.coq_prop (Zlength l * 2 ≤ _root_.Int.max_unsigned / 4 + 1)) :=
  @SllPred32Sig.sll_length_max

-- The bound does not rely on the legacy list/data/next spelling or offsets.
private def displacedFields : SllFieldAddrSig :=
  ⟨fun p => p + 16, fun p => p + 28⟩

theorem displaced_fields_two_nodes (Rules : CStoreRules32Sig) (x a b : Int) :
    Rules.derivable1
      (SllPredSig.sll (SllIntPtrCell Arch32 BigEndian Rules displacedFields) x [a, b])
      (DerivedPredSig.store_align4_n Arch32 Rules 4) :=
  SllPred32Sig.sll_length Rules displacedFields x [a, b]

end SllPred32Tests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`SimpleC.SL.PredModule.SllPred32Sig.sll_length,
      `SimpleC.SL.PredModule.SllPred32Sig.sll_length_max,
      `SllPred32Tests.length_signature, `SllPred32Tests.max_signature,
      `SllPred32Tests.displaced_fields_two_nodes] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing SLL32 theorem/signature: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    if (`SimpleC.SL.PredModule.SllPred32Sig).isPrefixOf publicName ||
        (`SllPred32Tests).isPrefixOf publicName then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "SLL32 source axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 6 do throwError "incomplete SLL32 audit: {count}"
  logInfo m!"SLL32: both Coq length bounds and displaced-field fixture; {count} declarations audited"
