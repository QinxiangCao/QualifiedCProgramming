import SimpleC.SL.Array2LibCore
import Lean.Util.CollectAxioms

namespace Array2LibCoreTests

open SimpleC.SL.CArch
open AUXLib
open SimpleC.SL.Array2LibCore
open SimpleC.SL.Array2LibCore.Array2LibCoreSig
open SimpleC.SL.ArrayLibCore.ArrayLibCoreSig
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.DerivedPredSigCompat
open SimpleC.SL.StoreAux
open SimpleC.SL.StoreAux.StoreLibSig

open Lean Elab Command

private def resolveApiDecls (ids : Array Syntax) : CommandElabM (Array Name) :=
  ids.mapM fun id => liftCoreM <| realizeGlobalConstNoOverloadWithInfo id

private def apiTypeHash (names : Array Name) : CommandElabM UInt64 := do
  let env ← getEnv
  let mut result := hash names.size
  for name in names do
    let some info := env.find? name
      | throwError "Array2 core API declaration '{name}' is missing"
    result := mixHash result (mixHash (hash name) (hash info.type))
  pure result

syntax (name := checkArray2CoreContract)
  "#check_array2_core_contract " "[" ident,* "]" " => " num : command

elab_rules : command
  | `(#check_array2_core_contract [$ids:ident,*] => $expected:num) => do
      let names ← resolveApiDecls ids
      let some expected := expected.raw.isNatLit?
        | throwErrorAt expected "expected a natural-number API type hash"
      let actual ← apiTypeHash names
      unless actual = expected.toUInt64 do
        throwError "Array2 core API type hash changed: expected {expected}, got {actual}"
      let allowedAxioms := #[``propext, ``Classical.choice, ``Quot.sound]
      for name in names do
        for axiomName in (← collectAxioms name) do
          unless allowedAxioms.contains axiomName do
            throwError "Array2 core declaration '{name}' depends on disallowed axiom '{axiomName}'"
      logInfo m!"Array2 core API contract verified for {names.size} declarations"

#check Array2LibCoreSig
#check Array2LibCoreSig.canonical
#check store_array_rec_to_undef_array_rec
#check store_array_to_undef_array
#check store_undef_array_rec_split_to_missing_i
#check store_undef_array_split_to_missing_i
#check Array2Lib.ElemArray
#check Array2Lib.row_addr
#check Array2Lib.row_at
#check Array2Lib.mixed_row_at
#check Array2Lib.undef_row_at
#check Array2Lib.full
#check Array2Lib.missing_i
#check Array2Lib.mixed_full
#check Array2Lib.mixed_missing_i
#check Array2Lib.undef_full
#check Array2Lib.undef_missing_i
#check Array2Lib.full_Zlength
#check Array2Lib.mixed_full_Zlength
#check Array2Lib.missing_i_Zlength
#check Array2Lib.mixed_missing_i_Zlength
#check Array2Lib.full_valid
#check Array2Lib.mixed_full_valid
#check Array2Lib.row_at_to_undef_row_at
#check Array2Lib.mixed_row_at_to_undef_row_at
#check Array2Lib.full_split_to_missing_i
#check Array2Lib.missing_i_merge_to_full
#check Array2Lib.mixed_full_split_to_mixed_missing_i
#check Array2Lib.mixed_missing_i_merge_to_mixed_full
#check Array2Lib.undef_full_split_to_undef_missing_i
#check Array2Lib.full_to_undef_full
#check Array2Lib.mixed_full_to_undef_full
#check Array2Lib.undef_full_valid

-- The 33-item manifest freezes names, complete types, binder order and visibility.
-- It also rejects dependencies outside the three expected Lean foundations.
#check_array2_core_contract [
  Array2LibCoreSig,
  Array2LibCoreSig.canonical,
  store_array_rec_to_undef_array_rec,
  store_array_to_undef_array,
  store_undef_array_rec_split_to_missing_i,
  store_undef_array_split_to_missing_i,
  Array2Lib.ElemArray,
  Array2Lib.row_addr,
  Array2Lib.row_at,
  Array2Lib.mixed_row_at,
  Array2Lib.undef_row_at,
  Array2Lib.full,
  Array2Lib.missing_i,
  Array2Lib.mixed_full,
  Array2Lib.mixed_missing_i,
  Array2Lib.undef_full,
  Array2Lib.undef_missing_i,
  Array2Lib.full_Zlength,
  Array2Lib.mixed_full_Zlength,
  Array2Lib.missing_i_Zlength,
  Array2Lib.mixed_missing_i_Zlength,
  Array2Lib.full_valid,
  Array2Lib.mixed_full_valid,
  Array2Lib.row_at_to_undef_row_at,
  Array2Lib.mixed_row_at_to_undef_row_at,
  Array2Lib.full_split_to_missing_i,
  Array2Lib.missing_i_merge_to_full,
  Array2Lib.mixed_full_split_to_mixed_missing_i,
  Array2Lib.mixed_missing_i_merge_to_mixed_full,
  Array2Lib.undef_full_split_to_undef_missing_i,
  Array2Lib.full_to_undef_full,
  Array2Lib.mixed_full_to_undef_full,
  Array2Lib.undef_full_valid
] => 7095360818506605981

-- These complete signatures ensure the general lemmas depend only on indexed
-- predicates, not on addresses, architectures or an element-cell instance.
example :
    (CRules : SeparationLogicSig) → (B : Type) →
    (P : Int → B → CRules.expr) → (U : Int → CRules.expr) →
    (∀ lo b, CRules.derivable1 (P lo b) (U lo)) →
    (lo hi : Int) → (l : List B) →
    CRules.derivable1 (indexed_seg CRules P lo hi l)
      (indexed_undef_seg CRules U lo hi (hi - lo).toNat) :=
  @store_array_rec_to_undef_array_rec

example :
    (CRules : SeparationLogicSig) → (B : Type) →
    (P : Int → B → CRules.expr) → (U : Int → CRules.expr) →
    (∀ lo b, CRules.derivable1 (P lo b) (U lo)) →
    (n : Int) → (l : List B) →
    CRules.derivable1 (indexed_full CRules P n l)
      (indexed_undef_full CRules U n) :=
  @store_array_to_undef_array

example :
    (CRules : SeparationLogicSig) → (U : Int → CRules.expr) →
    (lo i hi : Int) → (lo ≤ i ∧ i < hi) →
    CRules.derivable1 (indexed_undef_seg CRules U lo hi (hi - lo).toNat)
      (CRules.sepcon (U i)
        (indexed_undef_missing_i CRules U i lo hi (hi - lo).toNat)) :=
  @store_undef_array_rec_split_to_missing_i

example :
    (CRules : SeparationLogicSig) → (U : Int → CRules.expr) →
    (i n : Int) → (0 ≤ i ∧ i < n) →
    CRules.derivable1 (indexed_undef_full CRules U n)
      (CRules.sepcon (U i)
        (indexed_undef_missing_i CRules U i 0 n n.toNat)) :=
  @store_undef_array_split_to_missing_i

section

variable {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSigCompat.Sig CRules}
variable {SLibSig : StoreLibSigCompat CRules DePredSig}
variable (EC : ELEMENT_CELL Arch32 BigEndian CRules DePredSig SLibSig)

-- Contiguous matrices fold their row predicates directly over indices.
example (x n m : Int) (rows : List (List EC.A)) :
    Array2Lib.full EC x n m rows =
      indexed_full CRules (Array2Lib.row_at EC x m) n rows := rfl

example (x n m : Int) (rows : List (List (Option EC.A))) :
    Array2Lib.mixed_full EC x n m rows =
      indexed_full CRules (Array2Lib.mixed_row_at EC x m) n rows := rfl

example (x i lo hi m : Int) (rows : List (List EC.A)) :
    Array2Lib.missing_i EC x i lo hi m rows =
      indexed_missing_i CRules (Array2Lib.row_at EC x m) i lo hi rows := rfl

example (x i lo hi m : Int) (rows : List (List (Option EC.A))) :
    Array2Lib.mixed_missing_i EC x i lo hi m rows =
      indexed_missing_i CRules (Array2Lib.mixed_row_at EC x m) i lo hi rows := rfl

example (x n m : Int) :
    Array2Lib.undef_full EC x n m =
      indexed_undef_full CRules (Array2Lib.undef_row_at EC x m) n := rfl

example (x i lo hi m : Int) :
    Array2Lib.undef_missing_i EC x i lo hi m =
      indexed_undef_missing_i CRules (Array2Lib.undef_row_at EC x m)
        i lo hi (hi - lo).toNat := rfl

example (x n : Int) (row : List EC.A) :
    (Array2Lib.ElemArray EC).full x n row = ArrayLib.full EC x n row := rfl

example (x m i : Int) :
    Array2Lib.row_addr EC x m i = x + i * m * EC.sizeA := rfl

example (x m : Int) :
    Array2Lib.undef_full EC x 0 m =
      CRules.andp (CRules.coq_prop ((0 : Int) = 0)) CRules.emp := rfl

example (x m : Int) :
    Array2Lib.undef_full EC x (-1) m =
      CRules.andp (CRules.coq_prop ((0 : Int) = -1)) CRules.emp := rfl

example (x i m : Int) :
    Array2Lib.undef_missing_i EC x i 3 1 m =
      indexed_undef_missing_i CRules
        (Array2Lib.undef_row_at EC x m) i 3 1 0 := rfl

example (x i n m : Int) (h : 0 <= i ∧ i < n) :
    CRules.derivable1 (Array2Lib.undef_full EC x n m)
      (CRules.sepcon
        (ArrayLib.undef_full EC (Array2Lib.row_addr EC x m i) m)
        (Array2Lib.undef_missing_i EC x i 0 n m)) :=
  Array2Lib.undef_full_split_to_undef_missing_i EC x i n m h

example (x m : Int) :
    CRules.derivable1 (Array2Lib.undef_full EC x 3 m)
      (CRules.sepcon
        (ArrayLib.undef_full EC (Array2Lib.row_addr EC x m 0) m)
        (Array2Lib.undef_missing_i EC x 0 0 3 m)) :=
  Array2Lib.undef_full_split_to_undef_missing_i EC x 0 3 m (by omega)

example (x m : Int) :
    CRules.derivable1 (Array2Lib.undef_full EC x 3 m)
      (CRules.sepcon
        (ArrayLib.undef_full EC (Array2Lib.row_addr EC x m 2) m)
        (Array2Lib.undef_missing_i EC x 2 0 3 m)) :=
  Array2Lib.undef_full_split_to_undef_missing_i EC x 2 3 m (by omega)

example (x m : Int) (rows : List (List (Option EC.A))) :
    CRules.derivable1 (Array2Lib.mixed_full EC x 3 m rows)
      (CRules.sepcon
        (ArrayLib.mixed_full EC (Array2Lib.row_addr EC x m 0) m
          (Znth 0 rows []))
        (Array2Lib.mixed_missing_i EC x 0 0 3 m rows)) :=
  Array2Lib.mixed_full_split_to_mixed_missing_i EC x 0 3 m rows (by omega)

example (x m : Int) (rows : List (List (Option EC.A)))
    (row : List (Option EC.A)) :
    CRules.derivable1
      (CRules.sepcon
        (ArrayLib.mixed_full EC (Array2Lib.row_addr EC x m 2) m row)
        (Array2Lib.mixed_missing_i EC x 2 0 3 m rows))
      (Array2Lib.mixed_full EC x 3 m (replace_Znth 2 row rows)) :=
  Array2Lib.mixed_missing_i_merge_to_mixed_full EC x 2 3 m rows row (by omega)

example (x i n m : Int) (rows : List (List EC.A)) (row : List EC.A)
    (h : 0 <= i ∧ i < n) :
    CRules.derivable1
      (CRules.sepcon
        (ArrayLib.full EC (Array2Lib.row_addr EC x m i) m row)
        (Array2Lib.missing_i EC x i 0 n m rows))
      (Array2Lib.full EC x n m (replace_Znth i row rows)) :=
  Array2Lib.missing_i_merge_to_full EC x i n m rows row h

end

#print axioms SimpleC.SL.Array2LibCore.Array2LibCoreSig.store_array_to_undef_array
#print axioms SimpleC.SL.Array2LibCore.Array2LibCoreSig.store_undef_array_rec_split_to_missing_i
#print axioms SimpleC.SL.Array2LibCore.Array2LibCoreSig.Array2Lib.full_split_to_missing_i
#print axioms SimpleC.SL.Array2LibCore.Array2LibCoreSig.Array2Lib.missing_i_merge_to_full
#print axioms SimpleC.SL.Array2LibCore.Array2LibCoreSig.Array2Lib.undef_full_valid

section NewPublicContracts
variable {Arch : CArchSig} {Endian : CEndianSig} {CRules : SeparationLogicSig}
variable {DePredSig : DerivedPredSig Arch Endian CRules}
variable {SLibSig : StoreLibSig Arch Endian CRules DePredSig}

def row_at_shift_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x m shift i : Int) → (row : List EC.A) →
    Array2Lib.row_at EC (x + shift * (m * EC.sizeA)) m (i - shift) row =
      Array2Lib.row_at EC x m i row :=
  @Array2Lib.row_at_shift Arch Endian CRules DePredSig SLibSig

def undef_row_at_shift_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x m shift i : Int) →
    Array2Lib.undef_row_at EC (x + shift * (m * EC.sizeA)) m (i - shift) =
      Array2Lib.undef_row_at EC x m i :=
  @Array2Lib.undef_row_at_shift Arch Endian CRules DePredSig SLibSig

def undef_full_to_mixed_full_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) → (x n m : Int) →
    CRules.derivable1 (Array2Lib.undef_full EC x n m)
      (Array2Lib.mixed_full EC x n m (List.replicate n.toNat (List.replicate m.toNat none))) :=
  @Array2Lib.undef_full_to_mixed_full Arch Endian CRules DePredSig SLibSig

def mixed_full_to_full_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) → (rows : List (List EC.A)) →
    CRules.derivable1 (Array2Lib.mixed_full EC x n m (rows.map (List.map Option.some)))
      (Array2Lib.full EC x n m rows) :=
  @Array2Lib.mixed_full_to_full Arch Endian CRules DePredSig SLibSig

def full_flatten_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) → (rows : List (List EC.A)) → 0 ≤ m →
    CRules.derivable1 (Array2Lib.full EC x n m rows)
      (ArrayLib.full EC x (n * m) rows.flatten) :=
  @Array2Lib.full_flatten Arch Endian CRules DePredSig SLibSig

def full_unflatten_signature :
    (EC : ELEMENT_CELL Arch Endian CRules DePredSig SLibSig) →
    (x n m : Int) → (rows : List (List EC.A)) → Zlength rows = n →
    Forall (fun row => Zlength row = m) rows → 0 ≤ m →
    CRules.derivable1 (ArrayLib.full EC x (n * m) rows.flatten)
      (Array2Lib.full EC x n m rows) :=
  @Array2Lib.full_unflatten Arch Endian CRules DePredSig SLibSig

end NewPublicContracts

run_cmd do
  for name in #[``Array2Lib.row_at_shift, ``Array2Lib.undef_row_at_shift,
      ``Array2Lib.undef_full_to_mixed_full, ``Array2Lib.mixed_full_to_full,
      ``Array2Lib.full_flatten, ``Array2Lib.full_unflatten] do
    for ax in (← collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo "Array2: six new public signatures and axiom dependencies checked"

end Array2LibCoreTests
