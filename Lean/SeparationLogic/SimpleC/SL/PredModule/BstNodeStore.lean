import SimpleC.SL.PredModule.PredRulesSig
import SimpleC.SL.PredModule.BstKeyValue

namespace SimpleC.SL.PredModule

open SimpleC.SL.Mem
open SimpleC.SL.CArch
open SimpleC.SL.CommonAssertion
open SimpleC.SL.IntLib

/-- Source BstFieldAddrSig: field functions, without names, offsets or CEnv. -/
structure BstFieldAddrSig where
  key_addr : addr → addr
  value_addr : addr → addr
  left_addr : addr → addr
  right_addr : addr → addr

/-- Source BstNodeStoreSig. Key/value stores are arbitrary; link stores must
equal actual pointer stores under the explicitly chosen architecture/endian. -/
structure BstNodeStoreSig (Arch : CArchSig) (Endian : CEndianSig)
    (Rules : CStoreRulesSig Arch Endian) (KV : BstKeyValueSig) where
  key_addr : addr → addr
  value_addr : addr → addr
  left_addr : addr → addr
  right_addr : addr → addr
  valid_key : KV.key → Prop
  store_key : addr → KV.key → Rules.expr
  store_value : addr → KV.value → Rules.expr
  store_left : addr → addr → Rules.expr
  store_right : addr → addr → Rules.expr
  store_left_eq : ∀ p q, store_left p q =
    DerivedPredSig.store_ptr Arch Endian Rules (left_addr p) q
  store_right_eq : ∀ p q, store_right p q =
    DerivedPredSig.store_ptr Arch Endian Rules (right_addr p) q

/-- Source BstIntPtrNodeStore, specialized only in the payload types/stores.
The four field functions and the C architecture remain parameters. -/
def BstIntPtrNodeStore (Arch : CArchSig) (Endian : CEndianSig)
    (Rules : CStoreRulesSig Arch Endian) (Fields : BstFieldAddrSig) :
    BstNodeStoreSig Arch Endian Rules BstZKeyValue where
  key_addr := Fields.key_addr
  value_addr := Fields.value_addr
  left_addr := Fields.left_addr
  right_addr := Fields.right_addr
  valid_key := fun k => INT_MIN ≤ k ∧ k ≤ INT_MAX
  store_key := fun p k => DerivedPredSig.store_int Arch Endian Rules (Fields.key_addr p) k
  store_value := fun p v => DerivedPredSig.store_int Arch Endian Rules (Fields.value_addr p) v
  store_left := fun p q => DerivedPredSig.store_ptr Arch Endian Rules (Fields.left_addr p) q
  store_right := fun p q => DerivedPredSig.store_ptr Arch Endian Rules (Fields.right_addr p) q
  store_left_eq := fun _ _ => rfl
  store_right_eq := fun _ _ => rfl

end SimpleC.SL.PredModule
