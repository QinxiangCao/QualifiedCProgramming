import SimpleC.SL.CommonAssertion
import SimpleC.SL.ArrayLibCore.IndexedOperations
import Lean.PrivateName
import Lean.Util.CollectAxioms

open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.Mem
open Unifysl.LogicGenerator.demo932
open Lean Elab Command

namespace IndexedArrayTests

-- Fully explicit @ references check all six complete types: no hidden CEnv,
-- architecture, endian, element size, base address, or shift hypothesis.
def signature_indexed_seg :
    (R : SeparationLogicSig) → {A : Type} →
    (Int → A → R.expr) → Int → Int → List A → R.expr := @indexed_seg

def signature_indexed_missing_i :
    (R : SeparationLogicSig) → {A : Type} →
    (Int → A → R.expr) → Int → Int → Int → List A → R.expr := @indexed_missing_i

def signature_indexed_full :
    (R : SeparationLogicSig) → {A : Type} →
    (Int → A → R.expr) → Int → List A → R.expr := @indexed_full

def signature_indexed_undef_seg :
    (R : SeparationLogicSig) → (Int → R.expr) → Int → Int → Nat → R.expr :=
  @indexed_undef_seg

def signature_indexed_undef_missing_i :
    (R : SeparationLogicSig) → (Int → R.expr) → Int → Int → Int → Nat → R.expr :=
  @indexed_undef_missing_i

def signature_indexed_undef_full :
    (R : SeparationLogicSig) → (Int → R.expr) → Int → R.expr := @indexed_undef_full

def signature_seg_empty :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo hi : Int) → indexed_seg R P lo hi [] = R.andp (R.coq_prop (lo = hi)) R.emp :=
  @indexed_seg_empty

def signature_seg_unfold :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo hi : Int) → (a : A) → (l : List A) →
    indexed_seg R P lo hi (a :: l) = R.sepcon (P lo a) (indexed_seg R P (lo + 1) hi l) :=
  @indexed_seg_unfold

def signature_seg_empty_intro :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo : Int) → R.derivable1 R.emp (indexed_seg R P lo lo []) :=
  @indexed_seg_empty_intro

def signature_seg_merge :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo mid hi : Int) → (left right : List A) →
    R.derivable1 (R.sepcon (indexed_seg R P lo mid left) (indexed_seg R P mid hi right))
      (indexed_seg R P lo hi (left ++ right)) := @indexed_seg_merge

def signature_seg_append :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo hi : Int) → (l : List A) → (a : A) →
    R.derivable1 (R.sepcon (indexed_seg R P lo hi l) (P hi a))
      (indexed_seg R P lo (hi + 1) (l ++ [a])) := @indexed_seg_append

def signature_seg_reindex :
    (R : SeparationLogicSig) → {A : Type} → (P Q : Int → A → R.expr) →
    (shift lo hi : Int) → (l : List A) → (∀ i a, P i a = Q (i - shift) a) →
    R.derivable1 (indexed_seg R P lo hi l)
      (indexed_seg R Q (lo - shift) (hi - shift) l) := @indexed_seg_reindex

def signature_seg_decompose :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    («prefix» : List A) → (a : A) → (suffix : List A) → (lo hi : Int) →
    R.derivable1 (indexed_seg R P lo hi («prefix» ++ a :: suffix))
      (R.sepcon (R.sepcon (indexed_seg R P lo (lo + AUXLib.Zlength «prefix») «prefix»)
        (P (lo + AUXLib.Zlength «prefix») a))
        (indexed_seg R P (lo + AUXLib.Zlength «prefix» + 1) hi suffix)) :=
  @indexed_seg_decompose

def signature_seg_compose :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    («prefix» : List A) → (a : A) → (suffix : List A) → (lo hi : Int) →
    R.derivable1
      (R.sepcon (R.sepcon (indexed_seg R P lo (lo + AUXLib.Zlength «prefix») «prefix»)
        (P (lo + AUXLib.Zlength «prefix») a))
        (indexed_seg R P (lo + AUXLib.Zlength «prefix» + 1) hi suffix))
      (indexed_seg R P lo hi («prefix» ++ a :: suffix)) := @indexed_seg_compose

def signature_seg_split :
    (R : SeparationLogicSig) → {A : Type} → (P : Int → A → R.expr) →
    (lo mid hi : Int) → (values : List A) → (lo ≤ mid ∧ mid ≤ hi) →
    R.derivable1 (indexed_seg R P lo hi values)
      (R.sepcon (indexed_seg R P lo mid (AUXLib.sublist 0 (mid - lo) values))
        (indexed_seg R P mid hi (AUXLib.sublist (mid - lo) (hi - lo) values))) :=
  @indexed_seg_split

def signature_undef_seg_empty :
    (R : SeparationLogicSig) → (P : Int → R.expr) → (lo hi : Int) →
    indexed_undef_seg R P lo hi 0 = R.andp (R.coq_prop (lo = hi)) R.emp :=
  @indexed_undef_seg_empty

def signature_undef_seg_unfold :
    (R : SeparationLogicSig) → (P : Int → R.expr) → (lo hi : Int) → (n : Nat) →
    indexed_undef_seg R P lo hi (n + 1) =
      R.sepcon (P lo) (indexed_undef_seg R P (lo + 1) hi n) := @indexed_undef_seg_unfold

def signature_undef_full_unfold :
    (R : SeparationLogicSig) → (P : Int → R.expr) → (n : Int) → 0 < n →
    R.logic_equiv (indexed_undef_full R P n)
      (R.sepcon (P 0) (indexed_undef_seg R P 1 n (n - 1).toNat)) := @indexed_undef_full_unfold

def signature_undef_seg_reindex :
    (R : SeparationLogicSig) → (P Q : Int → R.expr) → (shift lo hi : Int) → (n : Nat) →
    (∀ i, P i = Q (i - shift)) →
    R.derivable1 (indexed_undef_seg R P lo hi n)
      (indexed_undef_seg R Q (lo - shift) (hi - shift) n) := @indexed_undef_seg_reindex

section Equations
variable (R : SeparationLogicSig) {A : Type}
variable (P : Int → A → R.expr) (U : Int → R.expr)

-- Equality, not merely entailment: the initialized nil branch must not keep
-- the old redundant pure [] = [] conjunction.
theorem seg_nil (lo hi : Int) :
    indexed_seg R P lo hi [] = R.andp (R.coq_prop (lo = hi)) R.emp := rfl

theorem seg_cons (lo hi : Int) (a : A) (rest : List A) :
    indexed_seg R P lo hi (a :: rest) =
      R.sepcon (P lo a) (indexed_seg R P (lo + 1) hi rest) := rfl

theorem missing_nil (i lo hi : Int) :
    indexed_missing_i R P i lo hi [] = R.coq_prop False := rfl

-- Check both head-hole and recursive-hole branches, including their exact
-- pure guards and the placement of sepcon under the second conjunction.
theorem missing_cons (i lo hi : Int) (a : A) (rest : List A) :
    indexed_missing_i R P i lo hi (a :: rest) =
      R.orp
        (R.andp (R.coq_prop (i = lo)) (indexed_seg R P (lo + 1) hi rest))
        (R.andp (R.coq_prop (i > lo))
          (R.sepcon (P lo a) (indexed_missing_i R P i (lo + 1) hi rest))) := rfl

theorem full_eq (n : Int) (l : List A) :
    indexed_full R P n l = indexed_seg R P 0 n l := rfl

theorem undef_seg_zero (lo hi : Int) :
    indexed_undef_seg R U lo hi 0 = R.andp (R.coq_prop (lo = hi)) R.emp := rfl

theorem undef_seg_succ (lo hi : Int) (n : Nat) :
    indexed_undef_seg R U lo hi (n + 1) =
      R.sepcon (U lo) (indexed_undef_seg R U (lo + 1) hi n) := rfl

theorem undef_missing_zero (i lo hi : Int) :
    indexed_undef_missing_i R U i lo hi 0 = R.coq_prop False := rfl

theorem undef_missing_succ (i lo hi : Int) (n : Nat) :
    indexed_undef_missing_i R U i lo hi (n + 1) =
      R.orp
        (R.andp (R.coq_prop (i = lo)) (indexed_undef_seg R U (lo + 1) hi n))
        (R.andp (R.coq_prop (i > lo))
          (R.sepcon (U lo) (indexed_undef_missing_i R U i (lo + 1) hi n))) := rfl

theorem undef_full_eq (n : Int) :
    indexed_undef_full R U n = indexed_undef_seg R U 0 n n.toNat := rfl

theorem undef_full_negative :
    indexed_undef_full R U (-3) = R.andp (R.coq_prop ((0 : Int) = -3)) R.emp := rfl

theorem undef_full_zero : indexed_undef_full R U 0 =
    R.andp (R.coq_prop ((0 : Int) = 0)) R.emp := rfl

end Equations

section Wrappers
variable (R : SeparationLogicSig) {A : Type}
variable (S : addr → Int → A → R.expr) (U : addr → Int → R.expr) (x : addr)

-- Function equalities preserve the entire remaining parameter sequence,
-- not just one concrete use of each old public wrapper.
theorem wrapper_seg :
    store_array_rec R S x = indexed_seg R (S x) := rfl
theorem wrapper_missing :
    store_array_missing_i_rec R S x = indexed_missing_i R (S x) := rfl
theorem wrapper_full :
    store_array R S x = indexed_full R (S x) := rfl
theorem wrapper_undef_seg :
    store_undef_array_rec R U x = indexed_undef_seg R (U x) := rfl
theorem wrapper_undef_missing :
    store_undef_array_missing_i_rec R U x = indexed_undef_missing_i R (U x) := rfl
theorem wrapper_undef_full :
    store_undef_array R U x = indexed_undef_full R (U x) := rfl

end Wrappers

-- Neither predicate describes memory or supplies any address/size hypotheses.
-- The same generic fold is instantiated after its definition with distinct P.
def genericFold (R : SeparationLogicSig) (P : Int → Bool → R.expr) : R.expr :=
  indexed_seg R P (-7) (-5) [false, true]

private def firstP (R : SeparationLogicSig) (i : Int) (b : Bool) : R.expr :=
  R.coq_prop (i < 0 ∧ b = true)

private def secondP (R : SeparationLogicSig) (i : Int) (b : Bool) : R.expr :=
  R.exp Int (fun n => R.coq_prop (n = i ∧ b = false))

theorem instantiate_first (R : SeparationLogicSig) :
    genericFold R (firstP R) =
      R.sepcon (firstP R (-7) false)
        (R.sepcon (firstP R (-6) true)
          (R.andp (R.coq_prop ((-5 : Int) = -5)) R.emp)) := rfl

theorem instantiate_second (R : SeparationLogicSig) :
    genericFold R (secondP R) =
      R.sepcon (secondP R (-7) false)
        (R.sepcon (secondP R (-6) true)
          (R.andp (R.coq_prop ((-5 : Int) = -5)) R.emp)) := rfl

theorem negative_shift_client (R : SeparationLogicSig) (P : Int → Bool → R.expr) :
    R.derivable1 (indexed_seg R P (-7) (-5) [false, true])
      (indexed_seg R (fun i a => P (i - 4) a) (-3) (-1) [false, true]) := by
  apply indexed_seg_reindex R P (fun i a => P (i - 4) a) (-4) (-7) (-5)
  intro i a
  congr 1
  omega

-- A private, inhabited assertion model distinguishes the negative-length
-- false pure guard from emp; this fixture is not a production memory model.
private def testRules : SeparationLogicSig where
  toContext := Facade.Smoke.Ctx
  mstore := fun _ _ _ => False
  mstore_noninit := fun _ _ => False
  mstore_mstore_noninit := by
    intro _ _ _ h
    exact False.elim h
  mstore_eqm := by
    intro _ _ _ _ _ h
    exact False.elim h
  dup_mstore_noninit := by
    intro _ _ h
    rcases h with ⟨_, _, _, hFalse, _⟩
    exact False.elim hFalse

theorem negative_length_not_emp :
    indexed_undef_full testRules (fun _ => testRules.emp) (-3) ≠ testRules.emp := by
  intro h
  have hnegative :
      indexed_undef_full testRules (fun _ => testRules.emp) (-3) PUnit.unit := by
    rw [h]
    exact True.intro
  have hzero : (0 : Int) = -3 := hnegative.1
  omega

end IndexedArrayTests

-- Audit the new definitions, old wrappers (and generated auxiliaries), plus
-- all public/private test declarations. No source-axiom whitelist is used.
run_cmd do
  let sourceNames := #[
    ``indexed_seg, ``indexed_missing_i, ``indexed_full,
    ``indexed_undef_seg, ``indexed_undef_missing_i, ``indexed_undef_full,
    ``store_array_rec, ``store_array_missing_i_rec, ``store_array,
    ``store_undef_array_rec, ``store_undef_array_missing_i_rec, ``store_undef_array,
    ``indexed_seg_empty, ``indexed_seg_unfold, ``indexed_seg_empty_intro,
    ``indexed_seg_merge, ``indexed_seg_append, ``indexed_seg_reindex,
    ``indexed_seg_decompose, ``indexed_seg_compose, ``indexed_seg_split,
    ``indexed_undef_seg_empty, ``indexed_undef_seg_unfold,
    ``indexed_undef_full_unfold, ``indexed_undef_seg_reindex]
  let env ← getEnv
  for name in sourceNames do
    unless env.contains name do
      throwError "missing indexed-array source declaration: {name}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let text := name.toString
    let publicName := privateToUserName name
    let sourceRelevant := sourceNames.any fun source =>
      source.isPrefixOf publicName
    if sourceRelevant || text.startsWith "IndexedArrayTests." ||
        text.startsWith "_private.IndexedArrayTests." then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "indexed-array source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Indexed arrays: 19 complete signatures, 25 source roots; {count} declarations audited without source axioms or sorryAx"
