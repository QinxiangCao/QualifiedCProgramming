From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Record Recordveci_t : Type := make_record_veci_t {
  veci_t_size : Z;
  veci_t_cap : Z;
  veci_t_ptr : Z
}.

Definition zero_record_veci_t : Recordveci_t :=
  make_record_veci_t 0 0 0.

Definition StructPredveci_t (x : Z) (v : Recordveci_t) : Assertion :=
  ((&(x # "veci_t" ->ₛ "size")) # Int  |-> v.(veci_t_size)) **
  ((&(x # "veci_t" ->ₛ "cap")) # Int  |-> v.(veci_t_cap)) **
  ((&(x # "veci_t" ->ₛ "ptr")) # Ptr  |-> v.(veci_t_ptr)).

Definition UndefStructPredveci_t (x : Z) : Assertion :=
  ((&(x # "veci_t" ->ₛ "size")) # Int  |->_) **
  ((&(x # "veci_t" ->ₛ "cap")) # Int  |->_) **
  ((&(x # "veci_t" ->ₛ "ptr")) # Ptr  |->_).

Lemma store_Predveci_t_to_undef : forall x v,
  StructPredveci_t x v |-- UndefStructPredveci_t x.
Proof.
  intros.
  unfold StructPredveci_t, UndefStructPredveci_t.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Predveci_t_to_align : forall x,
  UndefStructPredveci_t x |-- store_align_n (((0 + sizeof(INT)) + sizeof(INT)) + sizeof(PTR)).
Proof.
  intros.
  unfold UndefStructPredveci_t.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_int_align4.
  sep_apply store_align4_to_store_align.
  sep_apply undef_store_ptr_align.
  sep_apply (store_align_merge (4 * 1) (4 * 1)).
  sep_apply (store_align_merge ((4 * 1 + 4 * 1)) (sizeof(PTR))).
  replace ((((0 + sizeof(INT)) + sizeof(INT)) + sizeof(PTR))) with (((4 * 1 + 4 * 1) + sizeof(PTR))) by
    (simpl_nonptr_sizeof; ring).
  cancel.
Qed.

Lemma store_Predveci_t_to_align : forall x v,
  StructPredveci_t x v |-- store_align_n (((0 + sizeof(INT)) + sizeof(INT)) + sizeof(PTR)).
Proof.
  intros.
  sep_apply store_Predveci_t_to_undef.
  sep_apply undefstore_Predveci_t_to_align.
  cancel.
Qed.

