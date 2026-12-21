import SimpleC.SL.PredModule.BstKeyValue
import AUXLib.BinaryTree
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstKeyValueTests
open SimpleC.SL.PredModule

-- Full source constructor contract, with the redundant Eq-Proper law derived.
def interface_signature : (K V : Type) → (lt : K → K → Prop) →
    BstStrictOrder lt → (cmp : K → K → Ordering) →
    (∀ x y, BstCompareSpec (x = y) (lt x y) (lt y x) (cmp x y)) →
    DecidableEq K → (le : K → K → Prop) →
    (∀ x y, le x y ↔ lt x y ∨ x = y) → DecidableEq V → BstKeyValueSig :=
  @BstKeyValueSig.mk

theorem compatibility_signature : (KV : BstKeyValueSig) → (x x' y y' : KV.key) →
    x = x' → y = y' → (KV.key_lt x y ↔ KV.key_lt x' y') :=
  @BstKeyValueSig.key_lt_compat

def lt_signature : (KV : BstKeyValueSig) → LT KV.key := @BstKeyValueSig.ltInstance
def le_signature : (KV : BstKeyValueSig) → LE KV.key := @BstKeyValueSig.leInstance
def setoid_signature : (KV : BstKeyValueSig) → AUXLib.DecidableSetoid KV.key :=
  @BstKeyValueSig.decidableSetoid
def decidable_signature : (KV : BstKeyValueSig) → @DecidableLT KV.key KV.ltInstance :=
  @BstKeyValueSig.decidableLT

theorem setoid_signature_eq : (KV : BstKeyValueSig) → (x y : KV.key) →
    KV.decidableSetoid.eqv x y ↔ x = y := @BstKeyValueSig.setoid_eq

theorem trichotomy_signature : (KV : BstKeyValueSig) → (x y : KV.key) →
    KV.key_lt x y ∨ x = y ∨ KV.key_lt y x := @BstKeyValueSig.key_trichotomy

theorem asymmetry_signature : (KV : BstKeyValueSig) → {x y : KV.key} →
    KV.key_lt x y → ¬ KV.key_lt y x := @BstKeyValueSig.key_lt_asymm

theorem integer_carriers : BstZKeyValue.key = Int ∧ BstZKeyValue.value = Int := ⟨rfl, rfl⟩
theorem integer_compare_lt : BstZKeyValue.key_compare (-2) 3 = .lt := rfl
theorem integer_compare_eq : BstZKeyValue.key_compare 3 3 = .eq := rfl
theorem integer_compare_gt : BstZKeyValue.key_compare 3 (-2) = .gt := rfl

private abbrev ascending : BstKeyValueSig where
  key := Nat
  value := Bool
  key_lt := (· < ·)
  key_lt_strorder := ⟨fun _ h => by omega, fun h h' => by omega⟩
  key_compare := fun x y => if x < y then .lt else if x = y then .eq else .gt
  key_compare_spec := by
    intro x y
    split
    · exact .lt (by assumption)
    · split
      · exact .eq (by assumption)
      · exact .gt (by omega)
  key_eq_dec := inferInstance
  key_le := (· ≤ ·)
  key_le_lteq := by intros; omega
  value_eq_dec := inferInstance

private abbrev descending : BstKeyValueSig where
  key := Nat
  value := Bool
  key_lt := fun x y => y < x
  key_lt_strorder := ⟨fun _ h => by omega, fun h h' => by omega⟩
  key_compare := fun x y => if y < x then .lt else if x = y then .eq else .gt
  key_compare_spec := by
    intro x y
    split
    · exact .lt (by assumption)
    · split
      · exact .eq (by assumption)
      · exact .gt (by omega)
  key_eq_dec := inferInstance
  key_le := fun x y => y ≤ x
  key_le_lteq := by intros; omega
  value_eq_dec := inferInstance

-- These two computational consumers use the same Nat carrier and Bool payload,
-- selecting all instances locally; neither leaks an instance to the other.
private def insertAscending :=
  letI : LT ascending.key := ascending.ltInstance
  letI : AUXLib.DecidableSetoid ascending.key := ascending.decidableSetoid
  letI : DecidableLT ascending.key := ascending.decidableLT
  AUXLib.BinaryTree.insert (Key := ascending.key) (Value := ascending.value)

private def insertDescending :=
  letI : LT descending.key := descending.ltInstance
  letI : AUXLib.DecidableSetoid descending.key := descending.decidableSetoid
  letI : DecidableLT descending.key := descending.decidableLT
  AUXLib.BinaryTree.insert (Key := descending.key) (Value := descending.value)

theorem ascending_goes_left :
    insertAscending 1 true (.make_tree .empty 2 false .empty) =
      .make_tree (.make_tree .empty 1 true .empty) 2 false .empty := rfl

theorem descending_goes_right :
    insertDescending 1 true (.make_tree .empty 2 false .empty) =
      .make_tree .empty 2 false (.make_tree .empty 1 true .empty) := rfl

theorem opposite_le :
    (@LE.le ascending.key ascending.leInstance 1 2) ∧
    ¬ (@LE.le descending.key descending.leInstance 1 2) :=
  ⟨(by decide : (1 : Nat) ≤ 2), (by decide : ¬ (2 : Nat) ≤ 1)⟩

end BstKeyValueTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for name in #[`BstKeyValueTests.interface_signature, `BstKeyValueTests.lt_signature,
      `BstKeyValueTests.le_signature, `BstKeyValueTests.setoid_signature,
      `BstKeyValueTests.decidable_signature] do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete BST KV signature: {name}"
  for name in #[`BstKeyValueTests.compatibility_signature, `BstKeyValueTests.setoid_signature_eq,
      `BstKeyValueTests.trichotomy_signature, `BstKeyValueTests.asymmetry_signature,
      `SimpleC.SL.PredModule.BstKeyValueSig.key_trichotomy,
      `SimpleC.SL.PredModule.BstKeyValueSig.key_lt_asymm,
      `BstKeyValueTests.integer_carriers, `BstKeyValueTests.integer_compare_lt,
      `BstKeyValueTests.integer_compare_eq, `BstKeyValueTests.integer_compare_gt,
      `BstKeyValueTests.ascending_goes_left, `BstKeyValueTests.descending_goes_right,
      `BstKeyValueTests.opposite_le] do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST KV behavior theorem: {name}"
  let roots := #[`SimpleC.SL.PredModule.BstStrictOrder, `SimpleC.SL.PredModule.BstCompareSpec,
    `SimpleC.SL.PredModule.BstKeyValueSig, `SimpleC.SL.PredModule.BstZKeyValue]
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let sourceRelevant := roots.any (·.isPrefixOf publicName)
    let testRelevant := (`BstKeyValueTests).isPrefixOf publicName
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "BST KV source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 20 && testCount ≥ 18 do
    throwError "incomplete BST KV audit: source={sourceCount}, test={testCount}"
  logInfo m!"BST KV: {sourceCount} source / {testCount} test declarations audited; local Nat forward/reverse order, Bool payload"
