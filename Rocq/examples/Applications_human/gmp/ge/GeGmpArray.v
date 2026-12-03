Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From SimpleC.EE.Applications_human.gmp.ge Require Import GeGmpMatrix GeGmpMod.
From SimpleC.EE.Applications_human.gmp.minigmp Require Import GmpNumber GmpMul.

Import ListNotations.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope string.
Local Open Scope sac.

(* The QCP memory model used by this suite is 32-bit: [int] and pointers are
   both four bytes, so mini-gmp's two-int/one-pointer [__mpz_struct] occupies
   twelve bytes.  Alias sizes are otherwise opaque to Rocq; this is the one
   human-supplied ABI layout fact for the GE/GMP array representation, in the
   same style as the handwritten [PointArray] model. *)
Axiom sizeof_mpz_struct :
  sizeof_front_end_type (FET_alias "__mpz_struct") = 12.

Definition mpz_sizeof : Z := sizeof("__mpz_struct").

Lemma mpz_sizeof_eq_12 : mpz_sizeof = 12.
Proof.
  unfold mpz_sizeof.
  apply sizeof_mpz_struct.
Qed.

Lemma mpz_offset_nonnull:
  forall x i,
    0 <= x ->
    x <> NULL ->
    0 <= i ->
    x + i * mpz_sizeof <> NULL.
Proof.
  intros x i Hx Hx_nonnull Hi.
  rewrite mpz_sizeof_eq_12.
  unfold NULL in *.
  lia.
Qed.

Definition mpz_store (x: addr) (lo: Z) (z: Z): Assertion :=
  store_Z (x + lo * mpz_sizeof) z.

Module MpzArray.
  Definition full (x: addr) (n: Z) (l: list Z): Assertion :=
    store_array mpz_store x n l.

  Definition missing_i (x: addr) (i lo hi: Z) (l: list Z): Assertion :=
    store_array_missing_i_rec mpz_store x i lo hi l.

  Lemma full_length: forall x n (l: list Z),
    full x n l |-- “ Z.of_nat (List.length l) = n ”.
  Proof.
    intros.
    unfold full.
    apply store_array_length.
  Qed.

  Lemma full_Zlength: forall x n (l: list Z),
    full x n l |-- “ Zlength l = n ”.
  Proof.
    intros.
    rewrite Zlength_correct.
    apply full_length.
  Qed.

  Lemma missing_i_merge_to_full: forall x n m a (l: list Z),
    0 <= n < m ->
    mpz_store x n a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
  Proof.
    intros.
    unfold full, missing_i.
    apply store_array_missing_i_merge_to_array.
    exact H.
  Qed.

  Lemma full_split_to_missing_i: forall x n m (l: list Z) a,
    0 <= n < m ->
    full x m l |-- mpz_store x n (Znth n l a) ** missing_i x n 0 m l.
  Proof.
    intros.
    unfold full, missing_i.
    apply store_array_split_to_missing_i.
    exact H.
  Qed.
End MpzArray.

Definition mpz_array (x: addr) (n: Z) (l: list Z): Assertion :=
  MpzArray.full x n l.

Definition mpz_missing_i
  (x: addr) (i lo hi: Z) (l: list Z): Assertion :=
  MpzArray.missing_i x i lo hi l.

Lemma mpz_array_Zlength:
  forall x n l,
    mpz_array x n l |-- “ Zlength l = n ”.
Proof.
  intros.
  unfold mpz_array.
  apply MpzArray.full_Zlength.
Qed.

Lemma mpz_array_split:
  forall x idx n l default,
    0 <= idx < n ->
    mpz_array x n l
    |-- mpz_store x idx (Znth idx l default) **
        mpz_missing_i x idx 0 n l.
Proof.
  intros.
  unfold mpz_array, mpz_missing_i.
  apply MpzArray.full_split_to_missing_i.
  exact H.
Qed.

Lemma mpz_array_merge:
  forall x idx n v l,
    0 <= idx < n ->
    mpz_store x idx v **
    mpz_missing_i x idx 0 n l
    |-- mpz_array x n (replace_Znth idx v l).
Proof.
  intros.
  unfold mpz_array, mpz_missing_i.
  apply MpzArray.missing_i_merge_to_full.
  exact H.
Qed.

Definition mpz_raw_header (x : addr) (i : Z) : Assertion :=
  let cell : addr := (x + i * mpz_sizeof)%Z in
  &(cell # "__mpz_struct" ->ₛ "_mp_alloc") # Int |->_ **
  &(cell # "__mpz_struct" ->ₛ "_mp_size") # Int |->_ **
  &(cell # "__mpz_struct" ->ₛ "_mp_d") # Ptr |->_ .

Definition mpz_raw_range (x : addr) (lo hi : Z) : Assertion :=
  store_undef_array_rec mpz_raw_header x lo hi (Z.to_nat (hi - lo)%Z).

Lemma raw_snoc_rec__array_cleanup : forall k x lo hi,
  hi = lo + Z.of_nat k ->
  store_undef_array_rec mpz_raw_header x lo hi k ** mpz_raw_header x hi |--
  store_undef_array_rec mpz_raw_header x lo (hi + 1) (S k).
Proof.
  induction k; intros x lo hi H; simpl store_undef_array_rec.
  - Intros. subst hi. simpl Z.of_nat. rewrite Z.add_0_r.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; lia.
  - cancel (mpz_raw_header x lo).
    apply IHk. rewrite Nat2Z.inj_succ in H. lia.
Qed.

Lemma raw_snoc__array_cleanup : forall x i,
  0 <= i ->
  mpz_raw_range x 0 i ** mpz_raw_header x i |-- mpz_raw_range x 0 (i + 1).
Proof.
  intros x i Hi. unfold mpz_raw_range.
  replace (i - 0) with i by lia.
  replace (i + 1 - 0) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  apply raw_snoc_rec__array_cleanup. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma array_snoc__array_initialization : forall x lo hi l z,
  (store_array_rec mpz_store x lo hi l ** mpz_store x hi z |--
   store_array_rec mpz_store x lo (hi+1) (l ++ [z]))%sac.
Proof.
  intros x lo hi l z. revert lo.
  induction l as [|a l IH]; intros lo; simpl store_array_rec.
  - Intros. subst lo.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
  - sep_apply_l_atomic (IH (lo+1)). cancel.
Qed.

Definition UndefStructPred__mpz_struct (x : addr) : Assertion :=
  mpz_raw_header x 0.

Lemma raw_head__initialization : forall x lo hi,
  lo < hi -> SeparationLogic.naive_C_Rules.derivable1 (mpz_raw_range x lo hi)
  (SeparationLogic.naive_C_Rules.sepcon (mpz_raw_header x lo) (mpz_raw_range x (lo+1) hi)).
Proof.
  Import SeparationLogic CommonAssertion Mem ListLib.
  Import naive_C_Rules.
  intros x lo hi Hlt. unfold mpz_raw_range.
  replace (Z.to_nat (hi-lo)) with (S (Z.to_nat (hi-(lo+1)))) by lia.
  simpl store_undef_array_rec. cancel.
Qed.

Lemma raw_empty__initialization : forall x i,
  (mpz_raw_range x i i |-- emp)%sac.
Proof.
  Import naive_C_Rules.
  intros. unfold mpz_raw_range. rewrite Z.sub_diag. simpl.
  Intros. cancel.
Qed.

Lemma equal_cells_conflict__initialization : forall a b,
  a = b -> (a # Int |->_ ** b # Int |->_ |-- coq_prop False)%sac.
Proof.
  intros a b Heq. subst b. apply dup_undef_store_int.
Qed.

Lemma allocated_blocks_distinct__initialization : forall a b m k,
  0 < m -> 0 < k ->
  (mpz_raw_range a 0 m ** mpz_raw_range b 0 k |-- coq_prop (a <> b))%sac.
Proof.
  Import naive_C_Rules.
  Open Scope sac.
  Open Scope string_scope.
  intros a b m k Hm Hk.
  sep_apply_l_atomic (raw_head__initialization a 0 m Hm).
  sep_apply_l_atomic (raw_head__initialization b 0 k Hk).
  unfold mpz_raw_header. simpl. rewrite !Z.add_0_r.
  sepcon_assoc_change.
  destruct (Z.eq_dec a b) as [Heq|Hneq].
  - sep_apply (equal_cells_conflict__initialization
      (&(a # "__mpz_struct" ->ₛ "_mp_alloc"))
      (&(b # "__mpz_struct" ->ₛ "_mp_alloc")) ltac:(rewrite Heq; reflexivity)).
    Intros_p Hfalse. contradiction.
  - dump_pre_spatial. exact Hneq.
Qed.

Lemma array_snoc__initialization : forall x lo hi l z,
  (store_array_rec mpz_store x lo hi l ** mpz_store x hi z |--
  store_array_rec mpz_store x lo (hi+1) (l ++ [z]))%sac.
Proof.
  Import naive_C_Rules.
  intros x lo hi l z. revert lo.
  induction l as [|a l IH]; intros lo; simpl store_array_rec.
  - Intros. subst lo. split_pure_spatial; [cancel | split_pures; dump_pre_spatial; auto].
  - sep_apply_l_atomic (IH (lo+1)). cancel.
Qed.

Lemma mpz_head__clear_x : forall x i n l,
  i < n ->
  SeparationLogic.naive_C_Rules.derivable1
  (SeparationLogic.naive_C_Rules.store_array_rec mpz_store x i n l)
  (SeparationLogic.naive_C_Rules.sepcon (store_Z (x + i * mpz_sizeof) (Positional.Znth 0 l 0))
  (SeparationLogic.naive_C_Rules.store_array_rec mpz_store x (i+1) n (Positional.sublist 1 (n-i) l))).
Proof.
  Import SeparationLogic AUXLib.ListLib Interface.
  Import naive_C_Rules.
  Local Open Scope sac.
  intros x i n l Hi.
  prop_apply (store_array_rec_Zlength Z mpz_store x i n l).
  Intros_p Hl.
  destruct l as [|a l].
  - rewrite Zlength_nil in Hl. lia.
  - simpl store_array_rec.
    rewrite Znth0_cons.
    rewrite sublist_cons2 by lia.
    replace (n-i-1) with (Zlength l) by (rewrite Zlength_cons in Hl; lia).
    rewrite sublist_self.
    unfold mpz_store.
    cancel (store_Z (x + i * mpz_sizeof) a).
    cancel (store_array_rec mpz_store x (i+1) n l).
    reflexivity.
Qed.

Lemma raw_snoc_rec__clear_x : forall k x lo hi,
  Z.of_nat k = hi-lo ->
  (store_undef_array_rec mpz_raw_header x lo hi k ** mpz_raw_header x hi
  |-- store_undef_array_rec mpz_raw_header x lo (hi+1) (S k))%sac.
Proof.
  Import naive_C_Rules.
  Local Open Scope sac.
  induction k; intros x lo hi Hk; simpl store_undef_array_rec.
  - Intros_p Heq. subst hi.
    split_pure_spatial.
    + cancel (mpz_raw_header x lo).
    + split_pures; dump_pre_spatial; lia.
  - cancel (mpz_raw_header x lo).
    sep_apply_l_atomic (IHk x (lo+1) hi ltac:(lia)).
    simpl store_undef_array_rec.
    cancel.
Qed.

Lemma raw_snoc__clear_x : forall x i,
  0 <= i ->
  (mpz_raw_range x 0 i ** mpz_raw_header x i |-- mpz_raw_range x 0 (i+1))%sac.
Proof.
  Import naive_C_Rules.
  Local Open Scope sac.
  intros x i Hi. unfold mpz_raw_range.
  replace (i-0) with i by lia.
  replace (i+1-0) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  apply raw_snoc_rec__clear_x.
  rewrite Z2Nat.id by lia. lia.
Qed.

Lemma raw_snoc_rec__clear_work : forall k x lo hi,
  hi = lo + Z.of_nat k ->
  SeparationLogic.naive_C_Rules.derivable1
    (SeparationLogic.naive_C_Rules.sepcon
      (SeparationLogic.naive_C_Rules.store_undef_array_rec mpz_raw_header x lo hi k)
      (mpz_raw_header x hi))
    (SeparationLogic.naive_C_Rules.store_undef_array_rec mpz_raw_header x lo (hi + 1) (S k)).
Proof.
  Import SeparationLogic.naive_C_Rules.
  induction k; intros x lo hi H; simpl store_undef_array_rec.
  - Intros. subst hi. simpl Z.of_nat. rewrite Z.add_0_r.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial; lia.
  - cancel (mpz_raw_header x lo).
    apply IHk. rewrite Nat2Z.inj_succ in H. lia.
Qed.

Lemma raw_snoc__clear_work : forall x i,
  0 <= i ->
  SeparationLogic.naive_C_Rules.derivable1
    (SeparationLogic.naive_C_Rules.sepcon (mpz_raw_range x 0 i) (mpz_raw_header x i))
    (mpz_raw_range x 0 (i + 1)).
Proof.
  intros x i Hi. unfold mpz_raw_range.
  replace (i - 0) with i by lia.
  replace (i + 1 - 0) with (Z.succ i) by lia.
  rewrite Z2Nat.inj_succ by lia.
  apply raw_snoc_rec__clear_work. rewrite Z2Nat.id by lia. lia.
Qed.

Lemma mpz_arrays_distinct__array_ownership : forall a b m k la lb,
  0 < m -> 0 < k ->
  (mpz_array a m la ** mpz_array b k lb |-- coq_prop (a <> b))%sac.
Proof.
  Import naive_C_Rules.
  Local Open Scope sac.
  Local Open Scope string_scope.
  intros a b m k la lb Hm Hk.
  sep_apply_l_atomic (mpz_array_split a 0 m la 0 ltac:(lia)).
  sep_apply_l_atomic (mpz_array_split b 0 k lb 0 ltac:(lia)).
  unfold mpz_store.
  rewrite !Z.mul_0_l, !Z.add_0_r.
  unfold store_Z.
  Intros ptr_b size_b cap_b ptr_a size_a cap_a.
  destruct (Z.eq_dec a b) as [Heq | Hneq].
  - sep_apply_l_atomic (store_int_undef_store_int
      (&(a # "__mpz_struct" ->ₛ "_mp_alloc")) cap_a).
    sep_apply_l_atomic (store_int_undef_store_int
      (&(b # "__mpz_struct" ->ₛ "_mp_alloc")) cap_b).
    sep_apply (equal_cells_conflict__initialization
      (&(a # "__mpz_struct" ->ₛ "_mp_alloc"))
      (&(b # "__mpz_struct" ->ₛ "_mp_alloc")) ltac:(rewrite Heq; reflexivity)).
    Intros_p Hfalse. contradiction.
  - dump_pre_spatial. exact Hneq.
Qed.
