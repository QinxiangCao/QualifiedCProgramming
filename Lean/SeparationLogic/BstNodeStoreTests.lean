import SimpleC.SL.PredModule.BstNodeStore
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstNodeStoreTests
open SimpleC.SL.PredModule
open SimpleC.SL.CArch
open SimpleC.SL.Mem
open SimpleC.SL.CommonAssertion
open SimpleC.SL.IntLib

def fields_constructor_signature :
    (addr → addr) → (addr → addr) → (addr → addr) → (addr → addr) → BstFieldAddrSig :=
  @BstFieldAddrSig.mk

def fields_key_signature : BstFieldAddrSig → addr → addr := @BstFieldAddrSig.key_addr
def fields_value_signature : BstFieldAddrSig → addr → addr := @BstFieldAddrSig.value_addr
def fields_left_signature : BstFieldAddrSig → addr → addr := @BstFieldAddrSig.left_addr
def fields_right_signature : BstFieldAddrSig → addr → addr := @BstFieldAddrSig.right_addr

def constructor_signature : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → (KV : BstKeyValueSig) →
    (key_addr value_addr left_addr right_addr : addr → addr) →
    (KV.key → Prop) → (addr → KV.key → R.expr) → (addr → KV.value → R.expr) →
    (store_left store_right : addr → addr → R.expr) →
    (∀ p q, store_left p q = DerivedPredSig.store_ptr Arch Endian R (left_addr p) q) →
    (∀ p q, store_right p q = DerivedPredSig.store_ptr Arch Endian R (right_addr p) q) →
    BstNodeStoreSig Arch Endian R KV := @BstNodeStoreSig.mk

section Projections
variable (Arch : CArchSig) (Endian : CEndianSig)
variable (R : CStoreRulesSig Arch Endian) (KV : BstKeyValueSig)

def key_signature : BstNodeStoreSig Arch Endian R KV → addr → addr := BstNodeStoreSig.key_addr
def value_signature : BstNodeStoreSig Arch Endian R KV → addr → addr := BstNodeStoreSig.value_addr
def left_signature : BstNodeStoreSig Arch Endian R KV → addr → addr := BstNodeStoreSig.left_addr
def right_signature : BstNodeStoreSig Arch Endian R KV → addr → addr := BstNodeStoreSig.right_addr
def valid_signature : BstNodeStoreSig Arch Endian R KV → KV.key → Prop := BstNodeStoreSig.valid_key
def store_key_signature : BstNodeStoreSig Arch Endian R KV → addr → KV.key → R.expr :=
  BstNodeStoreSig.store_key
def store_value_signature : BstNodeStoreSig Arch Endian R KV → addr → KV.value → R.expr :=
  BstNodeStoreSig.store_value
def store_left_signature : BstNodeStoreSig Arch Endian R KV → addr → addr → R.expr :=
  BstNodeStoreSig.store_left
def store_right_signature : BstNodeStoreSig Arch Endian R KV → addr → addr → R.expr :=
  BstNodeStoreSig.store_right
theorem left_eq_signature : (S : BstNodeStoreSig Arch Endian R KV) → (p q : addr) →
    S.store_left p q = DerivedPredSig.store_ptr Arch Endian R (S.left_addr p) q :=
  BstNodeStoreSig.store_left_eq
theorem right_eq_signature : (S : BstNodeStoreSig Arch Endian R KV) → (p q : addr) →
    S.store_right p q = DerivedPredSig.store_ptr Arch Endian R (S.right_addr p) q :=
  BstNodeStoreSig.store_right_eq
end Projections

def intptr_signature : (Arch : CArchSig) → (Endian : CEndianSig) →
    (R : CStoreRulesSig Arch Endian) → BstFieldAddrSig →
    BstNodeStoreSig Arch Endian R BstZKeyValue := @BstIntPtrNodeStore

private def shiftedFields : BstFieldAddrSig :=
  ⟨fun p => p + 12, fun p => p + 20, fun p => p + 32, fun p => p + 48⟩

theorem intptr_valid_range (R : CStoreRulesSig Arch64 LittleEndian) (k : Int) :
    (BstIntPtrNodeStore Arch64 LittleEndian R shiftedFields).valid_key k ↔
      INT_MIN ≤ k ∧ k ≤ INT_MAX := Iff.rfl

theorem intptr_shifted_key (R : CStoreRulesSig Arch64 LittleEndian) (p k : Int) :
    (BstIntPtrNodeStore Arch64 LittleEndian R shiftedFields).store_key p k =
      DerivedPredSig.store_int Arch64 LittleEndian R (p + 12) k := rfl

theorem intptr_shifted_right (R : CStoreRulesSig Arch64 LittleEndian) (p q : Int) :
    (BstIntPtrNodeStore Arch64 LittleEndian R shiftedFields).store_right p q =
      DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 48) q := rfl

theorem intptr_ptr64_eight_bytes (R : CStoreRulesSig Arch64 LittleEndian) (p q : Int) :
    R.derivable1 ((BstIntPtrNodeStore Arch64 LittleEndian R shiftedFields).store_left p q)
      (DerivedPredSig.store_align_n Arch64 R 8) :=
  SimpleC.SL.StoreAux.StoreLibSig.store_ptr_align
    (Arch := Arch64) (Endian := LittleEndian) R (p + 32) q

private abbrev boolKV : BstKeyValueSig :=
  { BstZKeyValue with value := Bool, value_eq_dec := inferInstance }

private def boolStore (R : CStoreRulesSig Arch64 LittleEndian) :
    BstNodeStoreSig Arch64 LittleEndian R boolKV where
  key_addr := fun p => p + 4
  value_addr := fun p => p + 9
  left_addr := fun p => p + 24
  right_addr := fun p => p + 40
  valid_key := fun _ => True
  store_key := fun p k => DerivedPredSig.store_int Arch64 LittleEndian R (p + 4) k
  store_value := fun p b => DerivedPredSig.store_bool Arch64 R (p + 9) (if b then 1 else 0)
  store_left := fun p q => DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 24) q
  store_right := fun p q => DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 40) q
  store_left_eq := fun _ _ => rfl
  store_right_eq := fun _ _ => rfl

theorem bool_payload_true (R : CStoreRulesSig Arch64 LittleEndian) (p : Int) :
    (boolStore R).store_value p true = DerivedPredSig.store_bool Arch64 R (p + 9) 1 := rfl

theorem bool_payload_false (R : CStoreRulesSig Arch64 LittleEndian) (p : Int) :
    (boolStore R).store_value p false = DerivedPredSig.store_bool Arch64 R (p + 9) 0 := rfl

theorem bool_left_actual_pointer (R : CStoreRulesSig Arch64 LittleEndian) (p q : Int) :
    (boolStore R).store_left p q = DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 24) q :=
  (boolStore R).store_left_eq p q

theorem bool_valid_key_not_int_range (R : CStoreRulesSig Arch64 LittleEndian) :
    (boolStore R).valid_key (INT_MAX + 1) := True.intro

end BstNodeStoreTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `SimpleC.SL.PredModule
  let sourceManifest := #[root ++ `BstFieldAddrSig, root ++ `BstFieldAddrSig.mk,
    root ++ `BstFieldAddrSig.key_addr, root ++ `BstFieldAddrSig.value_addr,
    root ++ `BstFieldAddrSig.left_addr, root ++ `BstFieldAddrSig.right_addr,
    root ++ `BstNodeStoreSig, root ++ `BstNodeStoreSig.mk,
    root ++ `BstNodeStoreSig.key_addr, root ++ `BstNodeStoreSig.value_addr,
    root ++ `BstNodeStoreSig.left_addr, root ++ `BstNodeStoreSig.right_addr,
    root ++ `BstNodeStoreSig.valid_key, root ++ `BstNodeStoreSig.store_key,
    root ++ `BstNodeStoreSig.store_value, root ++ `BstNodeStoreSig.store_left,
    root ++ `BstNodeStoreSig.store_right, root ++ `BstNodeStoreSig.store_left_eq,
    root ++ `BstNodeStoreSig.store_right_eq, root ++ `BstIntPtrNodeStore]
  for name in sourceManifest do
    match env.find? name with
    | some (.inductInfo _) =>
        unless #[root ++ `BstFieldAddrSig, root ++ `BstNodeStoreSig].contains name do
          throwError "unexpected BST node inductive declaration: {name}"
    | some (.ctorInfo _) =>
        unless #[root ++ `BstFieldAddrSig.mk, root ++ `BstNodeStoreSig.mk].contains name do
          throwError "unexpected BST node constructor: {name}"
    | some (.thmInfo _) =>
        unless #[root ++ `BstNodeStoreSig.store_left_eq,
            root ++ `BstNodeStoreSig.store_right_eq].contains name do
          throwError "unexpected BST node proof projection: {name}"
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing/wrong-kind BST node source declaration: {name}"
  for suffix in #["fields_constructor_signature", "fields_key_signature", "fields_value_signature",
      "fields_left_signature", "fields_right_signature", "constructor_signature",
      "key_signature", "value_signature", "left_signature", "right_signature", "valid_signature",
      "store_key_signature", "store_value_signature", "store_left_signature", "store_right_signature",
      "intptr_signature"] do
    let name := Name.str `BstNodeStoreTests suffix
    match env.find? name with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing complete BST node signature: {name}"
  for suffix in #["left_eq_signature", "right_eq_signature", "intptr_valid_range",
      "intptr_shifted_key", "intptr_shifted_right", "intptr_ptr64_eight_bytes",
      "bool_payload_true", "bool_payload_false", "bool_left_actual_pointer", "bool_valid_key_not_int_range"] do
    let name := Name.str `BstNodeStoreTests suffix
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST node theorem: {name}"
  let roots := #[root ++ `BstFieldAddrSig, root ++ `BstNodeStoreSig, root ++ `BstIntPtrNodeStore]
  let mut sourceCount := 0
  let mut testCount := 0
  for (name, info) in env.constants.toList do
    let publicName := privateToUserName name
    let sourceRelevant := roots.any (·.isPrefixOf publicName)
    let testRelevant := (`BstNodeStoreTests).isPrefixOf publicName
    if sourceRelevant || testRelevant then
      if sourceRelevant then sourceCount := sourceCount + 1
      if testRelevant then testCount := testCount + 1
      match info with
      | .axiomInfo _ => throwError "BST node source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless sourceCount ≥ 20 && testCount ≥ 29 do
    throwError "incomplete BST node audit: source={sourceCount}, test={testCount}"
  logInfo m!"BST node store: {sourceCount} source / {testCount} test declarations audited; explicit Arch64 and Bool payload"
