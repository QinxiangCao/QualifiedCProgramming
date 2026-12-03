From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Local Open Scope sac.

Record Record__mpz_struct : Type := make_record___mpz_struct {
  __mpz_struct__mp_alloc : Z;
  __mpz_struct__mp_size : Z;
  __mpz_struct__mp_d : Z
}.

Definition zero_record___mpz_struct : Record__mpz_struct :=
  make_record___mpz_struct 0 0 0.

Definition StructPred__mpz_struct (x : Z) (v : Record__mpz_struct) : Assertion :=
  ((&(x # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |-> v.(__mpz_struct__mp_alloc)) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_size")) # Int  |-> v.(__mpz_struct__mp_size)) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |-> v.(__mpz_struct__mp_d)).

Definition UndefStructPred__mpz_struct (x : Z) : Assertion :=
  ((&(x # "__mpz_struct" ->ₛ "_mp_alloc")) # Int  |->_) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_size")) # Int  |->_) **
  ((&(x # "__mpz_struct" ->ₛ "_mp_d")) # Ptr  |->_).

Lemma store_Pred__mpz_struct_to_undef : forall x v,
  StructPred__mpz_struct x v |-- UndefStructPred__mpz_struct x.
Proof.
  intros.
  unfold StructPred__mpz_struct, UndefStructPred__mpz_struct.
  sep_apply store_int_undef_store_int.
  sep_apply store_int_undef_store_int.
  sep_apply store_ptr_undef_store_ptr.
  cancel.
Qed.

Lemma undefstore_Pred__mpz_struct_to_align : forall x,
  UndefStructPred__mpz_struct x |-- store_align_n (((0 + sizeof(INT)) + sizeof(INT)) + sizeof(PTR)).
Proof.
  intros.
  unfold UndefStructPred__mpz_struct.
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

Lemma store_Pred__mpz_struct_to_align : forall x v,
  StructPred__mpz_struct x v |-- store_align_n (((0 + sizeof(INT)) + sizeof(INT)) + sizeof(PTR)).
Proof.
  intros.
  sep_apply store_Pred__mpz_struct_to_undef.
  sep_apply undefstore_Pred__mpz_struct_to_align.
  cancel.
Qed.

