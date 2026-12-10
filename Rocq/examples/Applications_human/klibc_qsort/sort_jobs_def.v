From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Record RecordJob : Type := make_record_job {
  Job_priority : Z;
  Job_id : Z
}.

Definition zero_record_job : RecordJob :=
  make_record_job 0 0.

Definition StructPredJob (x : Z) (v : RecordJob) : Assertion :=
  ((&(x # "Job" ->ₛ "priority")) # UInt  |-> v.(Job_priority)) **
  ((&(x # "Job" ->ₛ "id")) # UInt  |-> v.(Job_id)).

Definition UndefStructPredJob (x : Z) : Assertion :=
  ((&(x # "Job" ->ₛ "priority")) # UInt  |->_) **
  ((&(x # "Job" ->ₛ "id")) # UInt  |->_).

Lemma store_PredJob_to_undef : forall x v,
  StructPredJob x v |-- UndefStructPredJob x.
Proof.
  intros.
  unfold StructPredJob, UndefStructPredJob.
  sep_apply store_uint_undef_store_uint.
  sep_apply store_uint_undef_store_uint.
  cancel.
Qed.

Lemma undefstore_PredJob_to_align : forall x,
  UndefStructPredJob x |-- store_align_n ((0 + sizeof(UINT)) + sizeof(UINT)).
Proof.
  intros.
  unfold UndefStructPredJob.
  sep_apply undef_store_uint_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_uint_align4.
  sep_apply store_align4_to_store_align.
  sep_apply (store_align_merge (4 * 1) (4 * 1)).
  replace (((0 + sizeof(UINT)) + sizeof(UINT))) with ((4 * 1 + 4 * 1)) by
    (simpl_nonptr_sizeof; ring).
  cancel.
Qed.

Lemma store_PredJob_to_align : forall x v,
  StructPredJob x v |-- store_align_n ((0 + sizeof(UINT)) + sizeof(UINT)).
Proof.
  intros.
  sep_apply store_PredJob_to_undef.
  sep_apply undefstore_PredJob_to_align.
  cancel.
Qed.

Module StoreStructJobAsElement <: ELEMENT_STORE.
  Definition A := RecordJob.
  Definition sizeA := ((0 + sizeof(UINT)) + sizeof(UINT)).
  Definition storeA (x: addr) (lo: Z) (a: RecordJob): Assertion :=
    (StructPredJob (x + lo * sizeA) a).
  Definition undefstoreA (x: addr) (lo: Z): Assertion :=
    (UndefStructPredJob (x + lo * sizeA)).

  Lemma store_to_undefstore : forall x lo a,
    storeA x lo a |-- undefstoreA x lo.
  Proof.
    intros.
    unfold storeA, undefstoreA.
    sep_apply store_PredJob_to_undef.
    cancel.
  Qed.

  Lemma storeA_shift : forall x n lo a,
    storeA (x + n * sizeA) lo a --||-- storeA x (lo + n) a.
  Proof.
    intros.
    unfold storeA.
    replace (x + n * sizeA + lo * sizeA) with (x + (lo + n) * sizeA) by lia.
    reflexivity.
  Qed.

  Lemma undefstoreA_shift : forall x n lo,
    undefstoreA (x + n * sizeA) lo --||-- undefstoreA x (lo + n).
  Proof.
    intros.
    unfold undefstoreA.
    replace (x + n * sizeA + lo * sizeA) with (x + (lo + n) * sizeA) by lia.
    reflexivity.
  Qed.

  Lemma store_to_align : forall x lo a, storeA x lo a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold storeA, sizeA.
    sep_apply store_PredJob_to_align.
    cancel.
  Qed.

  Lemma undefstore_to_align : forall x lo, undefstoreA x lo |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undefstoreA, sizeA.
    sep_apply undefstore_PredJob_to_align.
    cancel.
  Qed.

End StoreStructJobAsElement.

Module StructJobArray := ArrayLib (StoreStructJobAsElement).

