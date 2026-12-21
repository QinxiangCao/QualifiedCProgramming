From SimpleC.SL Require Import SeparationLogic.
Require Import Stdlib.ZArith.ZArith.

(**
  The common base required by reusable C predicates.  Concrete predicate
  families are derived from one instance of this signature, so arrays, lists,
  trees, and future generated record predicates all share the same [expr],
  builtin C environment, and scalar stores. Program layouts are supplied by a
  separate [CEnv] instance.
*)
Module Type CStoreRulesSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig).
  Include SeparationLogicSig.
  Include DerivedPredSig ArchImpl Endian.
  Include StoreLibSig ArchImpl Endian.
End CStoreRulesSig.

(** Extra normalization law used by the legacy 32-bit list-size lemmas. *)
Module Type CStoreRules32Sig.
  Include CStoreRulesSig Arch32 BigEndian.
  Local Open Scope sac_scope.
  Parameter store_ptr_align4_32 : forall x v,
    x # Ptr |-> v |-- store_align4_n 1%Z.
End CStoreRules32Sig.
