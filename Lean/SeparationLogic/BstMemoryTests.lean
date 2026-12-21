import SimpleC.SL.PredModule.BstMemory
import Lean.PrivateName
import Lean.Util.CollectAxioms

set_option autoImplicit false

namespace BstMemoryTests
open SimpleC.SL.PredModule SimpleC.SL.PredModule.BstPredWithStoreSig
open SimpleC.SL.CArch SimpleC.SL.Mem SimpleC.SL.CommonAssertion

section Generic
variable (Arch : CArchSig) (Endian : CEndianSig) (R : CStoreRulesSig Arch Endian)
variable (KV : BstKeyValueSig) (S : BstNodeStoreSig Arch Endian R KV)

def tree_signature : addr → tree KV → R.expr := store_tree Arch Endian R KV S
def pt_signature : addr → addr → partial_tree KV → R.expr := store_pt Arch Endian R KV S
def ptb_signature : addr → addr → partial_tree KV → R.expr := store_ptb Arch Endian R KV S
def map_signature : addr → mapping KV → R.expr := Bst.store_map Arch Endian R KV S

local notation "ST" => store_tree Arch Endian R KV S
local notation "SP" => store_pt Arch Endian R KV S
local notation "SPB" => store_ptb Arch Endian R KV S

theorem zero_signature : ∀ p tr, p = 0 →
    R.derivable1 (ST p tr) (R.andp (R.coq_prop (tr = .empty)) R.emp) :=
  store_tree_zero Arch Endian R KV S

theorem singleton_signature : ∀ p k v, p ≠ 0 → S.valid_key k →
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (S.store_key p k) (S.store_value p v))
        (S.store_left p 0)) (S.store_right p 0))
      (ST p (.make_tree .empty k v .empty)) := store_tree_size_1 Arch Endian R KV S

theorem fold_signature : ∀ p k v pl pr l r, p ≠ 0 → S.valid_key k →
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (S.store_key p k) (S.store_value p v)) (S.store_left p pl))
        (S.store_right p pr)) (ST pl l)) (ST pr r))
      (ST p (.make_tree l k v r)) := store_tree_make_tree Arch Endian R KV S

theorem pt_append_signature : ∀ p mid root pt1 pt2,
    R.derivable1 (R.sepcon (SP p mid pt1) (SP mid root pt2))
      (SP p root (pt1 ++ pt2)) := store_pt_app Arch Endian R KV S
theorem ptb_append_signature : ∀ p mid root pt1 pt2,
    R.derivable1 (R.sepcon (SPB p mid pt1) (SPB mid root pt2))
      (SPB p root (pt1 ++ pt2)) := store_ptb_app Arch Endian R KV S
theorem combine_signature : ∀ root p pt tr,
    R.derivable1 (R.sepcon (ST p tr) (SP p root pt))
      (ST root (combine_tree KV pt tr)) := store_combine Arch Endian R KV S

theorem slot_combine_signature : ∀ root p2 p pt tr,
    R.derivable1 (R.sepcon (R.sepcon (SPB p2 root pt)
      (DerivedPredSig.store_ptr Arch Endian R p2 p)) (ST p tr))
      (R.exp addr fun p_root => R.sepcon
        (DerivedPredSig.store_ptr Arch Endian R root p_root)
        (ST p_root (combine_tree KV pt tr))) := store_ptb_store_tree Arch Endian R KV S

theorem open_signature : ∀ p tr, p ≠ 0 → R.derivable1 (ST p tr)
    (R.exp (tree KV) fun l => R.exp KV.key fun k => R.exp KV.value fun v =>
      R.exp (tree KV) fun r => R.exp addr fun pl => R.exp addr fun pr =>
        R.andp (R.coq_prop (tr = .make_tree l k v r))
          (R.andp (R.coq_prop (S.valid_key k))
            (R.andp (R.coq_prop (p ≠ 0)) (R.andp (R.coq_prop (S.valid_key k))
              (R.sepcon (R.sepcon (R.sepcon (R.sepcon (R.sepcon
                (S.store_key p k) (S.store_value p v)) (S.store_left p pl))
                (S.store_right p pr)) (ST pl l)) (ST pr r)))))) :=
  store_tree_not_zero Arch Endian R KV S

theorem pt_left_signature : ∀ p fa bro k v tr, fa ≠ 0 → S.valid_key k →
    R.derivable1 (R.sepcon (R.sepcon (R.sepcon (R.sepcon
      (S.store_key fa k) (S.store_value fa v)) (S.store_left fa p))
      (S.store_right fa bro)) (ST bro tr)) (SP p fa [.LH k v tr]) :=
  store_pt_LH Arch Endian R KV S
theorem pt_right_signature : ∀ p fa bro k v tr, fa ≠ 0 → S.valid_key k →
    R.derivable1 (R.sepcon (R.sepcon (R.sepcon (R.sepcon
      (S.store_key fa k) (S.store_value fa v)) (S.store_right fa p))
      (S.store_left fa bro)) (ST bro tr)) (SP p fa [.RH k v tr]) :=
  store_pt_RH Arch Endian R KV S
theorem ptb_left_signature : ∀ slot fa bro k v tr, fa ≠ 0 → S.valid_key k →
    R.derivable1 (R.sepcon (R.sepcon (R.sepcon (R.sepcon
      (DerivedPredSig.store_ptr Arch Endian R slot fa) (S.store_key fa k))
      (S.store_value fa v)) (S.store_right fa bro)) (ST bro tr))
      (SPB (S.left_addr fa) slot [.LH k v tr]) := store_ptb_LH Arch Endian R KV S
theorem ptb_right_signature : ∀ slot fa bro k v tr, fa ≠ 0 → S.valid_key k →
    R.derivable1 (R.sepcon (R.sepcon (R.sepcon (R.sepcon
      (DerivedPredSig.store_ptr Arch Endian R slot fa) (S.store_key fa k))
      (S.store_value fa v)) (S.store_left fa bro)) (ST bro tr))
      (SPB (S.right_addr fa) slot [.RH k v tr]) := store_ptb_RH Arch Endian R KV S

theorem null_node_rejected (l r : tree KV) (k : KV.key) (v : KV.value) :
    ∀ state, ¬ ST 0 (.make_tree l k v r) state := by
  intro state h
  exact h.1 rfl

theorem invalid_key_rejected (p : addr) (l r : tree KV) (k : KV.key) (v : KV.value)
    (hk : ¬ S.valid_key k) : ∀ state, ¬ ST p (.make_tree l k v r) state := by
  intro state h
  exact hk h.2.1

theorem empty_tree_equation (p : addr) : ST p .empty =
    R.andp (R.coq_prop (p = 0)) R.emp := rfl
theorem empty_path_equation (p root : addr) : SP p root [] =
    R.andp (R.coq_prop (p = root)) R.emp := rfl
theorem empty_slot_path_equation (p root : addr) : SPB p root [] =
    R.andp (R.coq_prop (p = root)) R.emp := rfl
theorem map_equation (p : addr) (m : mapping KV) :
    Bst.store_map Arch Endian R KV S p m =
      R.exp (tree KV) (fun tr => R.andp (R.coq_prop (SearchTree KV tr))
        (R.andp (R.coq_prop (Abs KV tr m)) (ST p tr))) := rfl

end Generic

-- Non-Int data and intentionally shifted, 64-bit link fields. These tests use
-- the public store expressions, never array internals or a default CEnv.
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

theorem bool_singleton_fold (R : CStoreRulesSig Arch64 LittleEndian) (p : addr)
    (hp : p ≠ 0) : R.derivable1
    (R.sepcon (R.sepcon (R.sepcon
      (DerivedPredSig.store_int Arch64 LittleEndian R (p + 4) 3)
      (DerivedPredSig.store_bool Arch64 R (p + 9) 1))
      (DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 24) 0))
      (DerivedPredSig.store_ptr Arch64 LittleEndian R (p + 40) 0))
    (store_tree Arch64 LittleEndian R boolKV (boolStore R) p
      (.make_tree .empty 3 true .empty)) :=
  store_tree_size_1 Arch64 LittleEndian R boolKV (boolStore R) p 3 true hp True.intro

theorem shifted_left_slot_fold (R : CStoreRulesSig Arch64 LittleEndian)
    (slot fa bro : addr) (hfa : fa ≠ 0) (tr : tree boolKV) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (DerivedPredSig.store_ptr Arch64 LittleEndian R slot fa)
        (DerivedPredSig.store_int Arch64 LittleEndian R (fa + 4) 3))
        (DerivedPredSig.store_bool Arch64 R (fa + 9) 0))
        (DerivedPredSig.store_ptr Arch64 LittleEndian R (fa + 40) bro))
        (store_tree Arch64 LittleEndian R boolKV (boolStore R) bro tr))
      (store_ptb Arch64 LittleEndian R boolKV (boolStore R) (fa + 24) slot [.LH 3 false tr]) :=
  store_ptb_LH Arch64 LittleEndian R boolKV (boolStore R) slot fa bro 3 false tr hfa True.intro

theorem shifted_right_slot_fold (R : CStoreRulesSig Arch64 LittleEndian)
    (slot fa bro : addr) (hfa : fa ≠ 0) (tr : tree boolKV) :
    R.derivable1
      (R.sepcon (R.sepcon (R.sepcon (R.sepcon
        (DerivedPredSig.store_ptr Arch64 LittleEndian R slot fa)
        (DerivedPredSig.store_int Arch64 LittleEndian R (fa + 4) 3))
        (DerivedPredSig.store_bool Arch64 R (fa + 9) 1))
        (DerivedPredSig.store_ptr Arch64 LittleEndian R (fa + 24) bro))
        (store_tree Arch64 LittleEndian R boolKV (boolStore R) bro tr))
      (store_ptb Arch64 LittleEndian R boolKV (boolStore R) (fa + 40) slot [.RH 3 true tr]) :=
  store_ptb_RH Arch64 LittleEndian R boolKV (boolStore R) slot fa bro 3 true tr hfa True.intro

theorem mixed_path_slot_combine (R : CStoreRulesSig Arch64 LittleEndian)
    (root slot p : addr) (tr left right : tree boolKV) :
    R.derivable1
      (R.sepcon (R.sepcon
        (store_ptb Arch64 LittleEndian R boolKV (boolStore R) slot root
          [.LH 3 true right, .RH 5 false left])
        (DerivedPredSig.store_ptr Arch64 LittleEndian R slot p))
        (store_tree Arch64 LittleEndian R boolKV (boolStore R) p tr))
      (R.exp addr fun p_root => R.sepcon
        (DerivedPredSig.store_ptr Arch64 LittleEndian R root p_root)
        (store_tree Arch64 LittleEndian R boolKV (boolStore R) p_root
          (.make_tree left 5 false (.make_tree tr 3 true right)))) :=
  store_ptb_store_tree Arch64 LittleEndian R boolKV (boolStore R) root slot p
    [.LH 3 true right, .RH 5 false left] tr

end BstMemoryTests

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let base := `SimpleC.SL.PredModule.BstPredWithStoreSig
  for suffix in #[`store_tree, `store_pt, `store_ptb, `Bst.store_map] do
    match env.find? (base ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing BST memory definition: {suffix}"
  for suffix in #[`store_tree_zero, `store_tree_not_zero, `store_tree_size_1,
      `store_tree_make_tree, `store_pt_LH, `store_pt_RH, `store_ptb_LH,
      `store_ptb_RH, `store_pt_app, `store_ptb_app, `store_combine, `store_ptb_store_tree] do
    match env.find? (base ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST memory theorem: {suffix}"
  for suffix in #[`tree_signature, `pt_signature, `ptb_signature, `map_signature] do
    match env.find? (`BstMemoryTests ++ suffix) with
    | some (.defnInfo _) => pure ()
    | _ => throwError "missing BST memory definition signature: {suffix}"
  for suffix in #[`zero_signature, `singleton_signature, `fold_signature, `pt_append_signature,
      `ptb_append_signature, `combine_signature, `slot_combine_signature, `open_signature,
      `pt_left_signature, `pt_right_signature, `ptb_left_signature, `ptb_right_signature,
      `null_node_rejected, `invalid_key_rejected, `empty_tree_equation, `empty_path_equation,
      `empty_slot_path_equation, `map_equation, `bool_singleton_fold, `shifted_left_slot_fold,
      `shifted_right_slot_fold, `mixed_path_slot_combine] do
    match env.find? (`BstMemoryTests ++ suffix) with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing BST memory signature/behavior: {suffix}"
  let mut count := 0
  for (name, info) in env.constants.toList do
    let n := privateToUserName name
    if base.isPrefixOf n || (`BstMemoryTests).isPrefixOf n then
      count := count + 1
      match info with
      | .axiomInfo _ => throwError "BST memory source/test axiom: {name}"
      | _ => pure ()
      for ax in (← collectAxioms name) do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"
  unless count ≥ 90 do throwError "incomplete BST memory audit: {count}"
  logInfo m!"BST memory: four definition and 12 theorem signatures, ten equation/rejection/conditional Bool-Arch64 behaviors; {count} declarations audited"
