import SimpleC.SL.PredModule.SllPred
import Lean.PrivateName
import Lean.Util.CollectAxioms

open SimpleC.SL.Mem
open SimpleC.SL.PredModule.GenericSllPredSig
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace GenericSllPredTests

-- Complete @ signatures guard all dependencies, including the absence of
-- architecture, scalar-store, concrete-layout and fixed-payload parameters.
def signature_sll : (R : Facade.Context.{0, 0}) → (A : Type) →
    (addr → A → R.expr) → (addr → addr → R.expr) → addr → List A → R.expr :=
  @generic_sll

def signature_sllseg : (R : Facade.Context.{0, 0}) → (A : Type) →
    (addr → A → R.expr) → (addr → addr → R.expr) → addr → addr → List A → R.expr :=
  @generic_sllseg

def signature_sllbseg : (R : Facade.Context.{0, 0}) → (A : Type) →
    (addr → A → R.expr) → (addr → addr → R.expr) →
    (addr → addr) → addr → addr → List A → R.expr := @generic_sllbseg

def signature_zero : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x : addr) → (l : List A) → x = 0 →
    R.derivable1 (generic_sll R data link x l)
      (R.andp (R.coq_prop (l = [])) R.emp) := @generic_sll_zero

def signature_not_zero : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x : addr) → (l : List A) → x ≠ 0 →
    R.derivable1 (generic_sll R data link x l)
      (R.exp addr fun y => R.exp A fun a => R.exp (List A) fun l0 =>
        R.andp (R.coq_prop (l = a :: l0))
          (R.sepcon (R.sepcon (data x a) (link x y))
            (generic_sll R data link y l0))) := @generic_sll_not_zero

def signature_not_zero_list : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x : addr) → (l : List A) → x ≠ 0 →
    R.derivable1 (generic_sll R data link x l) (R.coq_prop (l ≠ [])) :=
  @generic_sll_not_zero'

def signature_seg_len1 : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x : addr) → (a : A) → (y : addr) → x ≠ 0 →
    R.derivable1 (R.sepcon (data x a) (link x y))
      (generic_sllseg R data link x y [a]) := @generic_sllseg_len1

def signature_seg_seg : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x y z : addr) → (l1 l2 : List A) →
    R.derivable1
      (R.sepcon (generic_sllseg R data link x y l1) (generic_sllseg R data link y z l2))
      (generic_sllseg R data link x z (l1 ++ l2)) := @generic_sllseg_sllseg

def signature_seg_sll : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x y : addr) → (l1 l2 : List A) →
    R.derivable1
      (R.sepcon (generic_sllseg R data link x y l1) (generic_sll R data link y l2))
      (generic_sll R data link x (l1 ++ l2)) := @generic_sllseg_sll

def signature_bseg_to_seg : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link slot : addr → addr → R.expr) →
    (link_addr : addr → addr) →
    (∀ x y, R.derivable1 (slot (link_addr x) y) (link x y)) →
    (x y z : addr) → (l : List A) →
    R.derivable1 (R.sepcon (generic_sllbseg R data slot link_addr x y l) (slot y z))
      (R.exp addr fun y' => R.sepcon (slot x y') (generic_sllseg R data link y' z l)) :=
  @generic_sllbseg_2_sllseg

def signature_bseg_len1 : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (slot : addr → addr → R.expr) →
    (link_addr : addr → addr) → (x y : addr) → (a : A) → y ≠ 0 →
    R.derivable1 (R.sepcon (slot x y) (data y a))
      (generic_sllbseg R data slot link_addr x (link_addr y) [a]) := @generic_sllbseg_len1

def signature_bseg_bseg : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (slot : addr → addr → R.expr) →
    (link_addr : addr → addr) → (x y z : addr) → (l1 l2 : List A) →
    R.derivable1
      (R.sepcon (generic_sllbseg R data slot link_addr x y l1)
        (generic_sllbseg R data slot link_addr y z l2))
      (generic_sllbseg R data slot link_addr x z (l1 ++ l2)) := @generic_sllbseg_sllbseg

def signature_seg_zero : (R : Facade.Context.{0, 0}) → (A : Type) →
    (data : addr → A → R.expr) → (link : addr → addr → R.expr) →
    (x : addr) → (l : List A) →
    R.derivable1 (generic_sllseg R data link x 0 l) (generic_sll R data link x l) :=
  @generic_sllseg_0_sll

theorem string_singleton_fold (R : Facade.Context.{0, 0})
    (data : addr → String → R.expr) (link : addr → addr → R.expr) :
    R.derivable1 (R.sepcon (data 7 "payload") (link 7 0))
      (generic_sll R data link 7 ["payload"]) :=
  R.derivable1_trans _ _ _
    (generic_sllseg_len1 R data link 7 "payload" 0 (by decide))
    (generic_sllseg_0_sll R data link 7 ["payload"])

theorem bool_segments_append (R : Facade.Context.{0, 0})
    (data : addr → Bool → R.expr) (link : addr → addr → R.expr) (x y z : addr) :
    R.derivable1
      (R.sepcon (generic_sllseg R data link x y [true])
        (generic_sllseg R data link y z [false]))
      (generic_sllseg R data link x z [true, false]) :=
  generic_sllseg_sllseg R data link x y z [true] [false]

theorem string_slot_conversion (R : Facade.Context.{0, 0})
    (data : addr → String → R.expr) (slot : addr → addr → R.expr)
    (link_addr : addr → addr) (x y z : addr) :
    R.derivable1
      (R.sepcon (generic_sllbseg R data slot link_addr x y ["a", "b"]) (slot y z))
      (R.exp addr fun first => R.sepcon (slot x first)
        (generic_sllseg R data (fun p q => slot (link_addr p) q) first z ["a", "b"])) :=
  generic_sllbseg_2_sllseg R data (fun p q => slot (link_addr p) q) slot link_addr
    (fun _ _ => R.derivable1_refl _) x y z ["a", "b"]

private def stringData (p : addr) (s : String) : Facade.Smoke.Ctx.expr :=
  fun _ => p = 7 ∧ s = "payload"

private def stringLink (p q : addr) : Facade.Smoke.Ctx.expr :=
  fun _ => p = 7 ∧ q = 0

-- An actual satisfying heap excludes a vacuous polymorphism-only regression.
theorem string_heap_inhabited :
    generic_sll Facade.Smoke.Ctx stringData stringLink 7 ["payload"] PUnit.unit := by
  apply string_singleton_fold Facade.Smoke.Ctx stringData stringLink
  exact ⟨PUnit.unit, PUnit.unit, True.intro, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem null_nonempty_rejected :
    ¬ generic_sll Facade.Smoke.Ctx stringData stringLink 0 ["payload"] PUnit.unit := by
  intro h
  have hnil := generic_sll_zero Facade.Smoke.Ctx stringData stringLink
    0 ["payload"] rfl PUnit.unit h
  have hbad : (["payload"] : List String) = [] := hnil.1
  cases hbad

end GenericSllPredTests

run_cmd do
  let definitionNames := #[``generic_sll, ``generic_sllseg, ``generic_sllbseg]
  let theoremNames := #[``generic_sll_zero, ``generic_sll_not_zero, ``generic_sll_not_zero',
    ``generic_sllseg_len1, ``generic_sllseg_sllseg, ``generic_sllseg_sll,
    ``generic_sllbseg_2_sllseg, ``generic_sllbseg_len1, ``generic_sllbseg_sllbseg,
    ``generic_sllseg_0_sll]
  let signatureNames := #[``GenericSllPredTests.signature_sll,
    ``GenericSllPredTests.signature_sllseg, ``GenericSllPredTests.signature_sllbseg,
    ``GenericSllPredTests.signature_zero, ``GenericSllPredTests.signature_not_zero,
    ``GenericSllPredTests.signature_not_zero_list, ``GenericSllPredTests.signature_seg_len1,
    ``GenericSllPredTests.signature_seg_seg, ``GenericSllPredTests.signature_seg_sll,
    ``GenericSllPredTests.signature_bseg_to_seg, ``GenericSllPredTests.signature_bseg_len1,
    ``GenericSllPredTests.signature_bseg_bseg, ``GenericSllPredTests.signature_seg_zero]
  let behaviorNames := #[``GenericSllPredTests.string_singleton_fold,
    ``GenericSllPredTests.bool_segments_append, ``GenericSllPredTests.string_slot_conversion,
    ``GenericSllPredTests.string_heap_inhabited, ``GenericSllPredTests.null_nonempty_rejected]
  let env ← getEnv
  for name in definitionNames ++ signatureNames do
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | some _ => throwError "generic SLL definition/signature has unexpected kind: {name}"
    | none => throwError "missing generic SLL definition/signature: {name}"
  for name in theoremNames ++ behaviorNames do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | some _ => throwError "generic SLL theorem has unexpected kind: {name}"
    | none => throwError "missing generic SLL theorem: {name}"
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let sourceRelevant := (`SimpleC.SL.PredModule.GenericSllPredSig).isPrefixOf publicName
    let testRelevant := (`GenericSllPredTests).isPrefixOf publicName
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "generic SLL source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 14 && testCount ≥ 20 do
    throwError "incomplete generic SLL audit: source={sourceCount}, test={testCount}"
  logInfo m!"Generic SLL: 3 definitions, 10 theorem signatures and 5 behavior roots; {sourceCount} source and {testCount} test/private declarations audited without new axioms or sorryAx"
