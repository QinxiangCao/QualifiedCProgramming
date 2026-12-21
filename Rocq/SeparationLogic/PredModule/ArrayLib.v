(** Standard one-dimensional array predicates. *)
Require Import Stdlib.Strings.String.
Require Import Corelib.Init.Datatypes.
Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap ListLib.
From compcert.lib Require Import Integers.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem CommonAssertion StoreAux.
From SimpleC.SL.PredModule Require Export ArrayLibCore.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Import ListNotations.
Local Open Scope list.

Module Type ArrayLibSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (CRules: SeparationLogicSig)
  (DePredSig : DerivedPredSig ArchImpl Endian CRules)
  (SLibSig : StoreLibSig ArchImpl Endian CRules DePredSig).

Include ArrayLibCoreSig ArchImpl Endian CRules DePredSig SLibSig.

Import CRules.
Import DePredSig.
Import SLibSig.
Local Open Scope sac_scope.

Module StoreBoolAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_bool.
  Definition undef_cell := undef_store_bool.
  Definition sizeA := sizeof(BOOL).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_bool_undef_store_bool.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_bool_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_bool_align.
  Qed.


End StoreBoolAsElement.

Lemma StoreBoolAsElement_sizeA_eq : StoreBoolAsElement.sizeA = 1.
Proof. unfold StoreBoolAsElement.sizeA; lia. Qed.

Module BoolArray := ArrayLib (StoreBoolAsElement).

Module StoreCharAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_char.
  Definition undef_cell := undef_store_char.
  Definition sizeA := sizeof(CHAR).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_char_undef_store_char.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_char_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_char_align.
  Qed.


End StoreCharAsElement.

Lemma StoreCharAsElement_sizeA_eq : StoreCharAsElement.sizeA = 1.
Proof. unfold StoreCharAsElement.sizeA; lia. Qed.

Module CharArray := ArrayLib (StoreCharAsElement).

Lemma CharArray_at_store : forall x n a,
  CharArray.at_ x n a --||--
  (x + n * sizeof(CHAR)) # Char |-> a.
Proof.
  intros.
  unfold CharArray.at_, CharArray.index_addr,
         StoreCharAsElement.cell, StoreCharAsElement.sizeA.
  reflexivity.
Qed.

Lemma CharArray_undef_at_store : forall x n,
  CharArray.undef_at x n --||--
  (x + n * sizeof(CHAR)) # Char |->_.
Proof.
  intros.
  unfold CharArray.undef_at, CharArray.index_addr,
         StoreCharAsElement.undef_cell, StoreCharAsElement.sizeA.
  reflexivity.
Qed.

Lemma CharArray_full_split_to_missing_i_store : forall x n m (l : list Z) a,
  0 <= n < m ->
  CharArray.full x m l |--
    (x + n * sizeof(CHAR)) # Char |-> Znth n l a **
    CharArray.missing_i x n 0 m l.
Proof.
  intros.
  change ((x + n * sizeof(CHAR)) # Char |-> Znth n l a)
    with (CharArray.at_ x n (Znth n l a)).
  apply CharArray.full_split_to_missing_i; auto.
Qed.

Lemma CharArray_missing_i_merge_to_full_store : forall x n m a (l : list Z),
  0 <= n < m ->
  (x + n * sizeof(CHAR)) # Char |-> a **
  CharArray.missing_i x n 0 m l |--
    CharArray.full x m (replace_Znth n a l).
Proof.
  intros.
  change ((x + n * sizeof(CHAR)) # Char |-> a)
    with (CharArray.at_ x n a).
  apply CharArray.missing_i_merge_to_full; auto.
Qed.

Module StoreUCharAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_uchar.
  Definition undef_cell := undef_store_uchar.
  Definition sizeA := sizeof(UCHAR).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_uchar_undef_store_uchar.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_uchar_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_uchar_align.
  Qed.


End StoreUCharAsElement.

Lemma StoreUCharAsElement_sizeA_eq : StoreUCharAsElement.sizeA = 1.
Proof. unfold StoreUCharAsElement.sizeA; lia. Qed.

Module UCharArray := ArrayLib (StoreUCharAsElement).

Fixpoint union_uchar_chunks (p : addr) (sizes : list Z) : Assertion :=
  match sizes with
  | nil => emp
  | n :: sizes' =>
      UCharArray.undef_full p n ** union_uchar_chunks (p + n) sizes'
  end.

Fixpoint union_uchar_chunks_size (sizes : list Z) : Z :=
  match sizes with
  | nil => 0
  | n :: sizes' => n + union_uchar_chunks_size sizes'
  end.

Lemma union_uchar_chunks_size_nonnegative : forall sizes,
  Forall (fun n => 0 <= n) sizes ->
  0 <= union_uchar_chunks_size sizes.
Proof.
  intros sizes Hsizes.
  induction Hsizes; simpl; lia.
Qed.

Lemma union_uchar_chunks_to_full : forall p sizes,
  Forall (fun n => 0 <= n) sizes ->
  union_uchar_chunks p sizes |--
  UCharArray.undef_full p (union_uchar_chunks_size sizes).
Proof.
  intros p sizes Hsizes.
  revert p.
  induction Hsizes as [| n sizes Hn Hsizes IH]; intros p; simpl.
  - rewrite UCharArray.undef_full_empty. entailer!.
  - sep_apply (IH (p + n)).
    replace (p + n) with (p + n * 1) by lia.
    rewrite derivable1_sepcon_comm.
    pose proof (union_uchar_chunks_size_nonnegative sizes Hsizes) as Htail.
    pose proof (UCharArray.undef_full_merge_to_undef_full
      p n (n + union_uchar_chunks_size sizes) ltac:(lia)) as Hmerge.
    replace (n + union_uchar_chunks_size sizes - n)
      with (union_uchar_chunks_size sizes) in Hmerge by lia.
    sep_apply Hmerge.
    entailer!.
Qed.

Lemma union_uchar_full_to_chunks : forall p sizes,
  Forall (fun n => 0 <= n) sizes ->
  UCharArray.undef_full p (union_uchar_chunks_size sizes) |--
  union_uchar_chunks p sizes.
Proof.
  intros p sizes Hsizes.
  revert p.
  induction Hsizes as [| n sizes Hn Hsizes IH]; intros p; simpl.
  - rewrite UCharArray.undef_full_empty. entailer!.
  - pose proof (union_uchar_chunks_size_nonnegative sizes Hsizes) as Htail.
    pose proof (UCharArray.undef_full_split_to_undef_full
      p n (n + union_uchar_chunks_size sizes) ltac:(lia)) as Hsplit.
    replace (n + union_uchar_chunks_size sizes - n)
      with (union_uchar_chunks_size sizes) in Hsplit by lia.
    sep_apply Hsplit.
    replace (p + n * 1) with (p + n) by lia.
    sep_apply (IH (p + n)).
    entailer!.
Qed.

(**
  Byte-level bridges used by generated union field-switch strategies.  They
  live in the reusable store library rather than in a program-specific Coq
  printer: a C object can be overwritten through another union member only
  after its entire representation has been exposed as uninitialised bytes.
*)
Lemma union_aligned_weaken : forall whole part p,
  0 < whole -> 0 < part -> whole mod part = 0 ->
  aligned whole p -> aligned part p.
Proof.
  intros whole part p Hwhole Hpart Hdiv Hp.
  unfold aligned in *.
  apply Z.mod_divide; try lia.
  apply Z.mod_divide in Hdiv; try lia.
  apply Z.mod_divide in Hp; try lia.
  destruct Hdiv as [k Hk].
  destruct Hp as [q Hq].
  subst whole p.
  exists (q * k).
  ring.
Qed.

Lemma union_aligned_add_stride : forall a p stride,
  0 < a -> aligned a p -> stride mod a = 0 ->
  aligned a (p + stride).
Proof.
  intros a p stride Ha Hp Hstride.
  unfold aligned in *.
  apply Z.mod_divide; try lia.
  apply Z.mod_divide in Hp; try lia.
  apply Z.mod_divide in Hstride; try lia.
  destruct Hp as [q Hq].
  destruct Hstride as [k Hk].
  subst p stride.
  exists (q + k).
  ring.
Qed.

Lemma uchar_indexed_seg_bytes : forall n (bytes : Vector.t Z n) x lo,
  indexed_seg (UCharArray.at_ x) lo (lo + Z.of_nat n) (Vector.to_list bytes)
    --||-- store_bytes_as store_uchar (x + lo) bytes.
Proof.
  induction n as [|n IH]; intros bytes x lo.
  - apply (Vector.case0 (fun bytes =>
      indexed_seg (UCharArray.at_ x) lo (lo + Z.of_nat 0) (Vector.to_list bytes)
        --||-- store_bytes_as store_uchar (x + lo) bytes));
      simpl; split; entailer!.
  - apply (Vector.caseS' bytes). intros a tail.
    rewrite Nat2Z.inj_succ.
    replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
    cbn [Vector.to_list indexed_seg store_bytes_as Vector.hd Vector.tl].
    rewrite (IH tail x (lo + 1)).
    unfold UCharArray.at_, UCharArray.index_addr, StoreUCharAsElement.cell,
      StoreUCharAsElement.sizeA.
    replace (x + lo * 1) with (x + lo) by ring.
    replace (x + (lo + 1)) with (x + lo + 1) by ring.
    reflexivity.
Qed.

Lemma uchar_full_bytes : forall n p (bytes : Vector.t Z n),
  UCharArray.full p (Z.of_nat n) (Vector.to_list bytes)
    --||-- store_bytes_as store_uchar p bytes.
Proof.
  intros n p bytes.
  unfold UCharArray.full, UCharArray.seg.
  pose proof (uchar_indexed_seg_bytes n bytes p 0) as H.
  replace (p + 0) with p in H by lia.
  replace (0 + Z.of_nat n) with (Z.of_nat n) in H by lia.
  exact H.
Qed.

Lemma uchar_full_to_store_integer : forall n align p (bytes : Vector.t Z n) v,
  (0 < n)%nat -> aligned align p ->
  merge_n_bytes bytes v -> valid_signed_value n v ->
  UCharArray.full p (Z.of_nat n) (Vector.to_list bytes) |-- store_integer n align p v.
Proof.
  intros n align p bytes v Hn Halign Hmerge Hvalue.
  unfold store_integer. rewrite store_number_as_uchar_bytes by exact Hn.
  Exists bytes. rewrite uchar_full_bytes. entailer!.
Qed.

Lemma uchar_full_to_store_uinteger : forall n align p (bytes : Vector.t Z n) v,
  (0 < n)%nat -> aligned align p ->
  merge_n_bytes bytes v -> valid_unsigned_value n v ->
  UCharArray.full p (Z.of_nat n) (Vector.to_list bytes) |-- store_uinteger n align p v.
Proof.
  intros n align p bytes v Hn Halign Hmerge Hvalue.
  unfold store_uinteger. rewrite store_number_as_uchar_bytes by exact Hn.
  Exists bytes. rewrite uchar_full_bytes. entailer!.
Qed.

Lemma union_bytes_to_indexed_uchar : forall n x lo,
  valid_addr_range (x + lo) (Z.of_nat n) ->
  undef_store_bytes (x + lo) n |--
  indexed_undef_seg (UCharArray.undef_at x) lo (lo + Z.of_nat n) n.
Proof.
  induction n as [|n IH]; intros x lo Hrange.
  - simpl. entailer!.
  - rewrite Nat2Z.inj_succ.
    replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
    simpl indexed_undef_seg. simpl undef_store_bytes.
    replace (x + lo + 1) with (x + (lo + 1)) by lia.
    sep_apply (IH x (lo + 1) ltac:(unfold valid_addr_range in *; lia)).
    unfold UCharArray.undef_at, UCharArray.index_addr,
      StoreUCharAsElement.undef_cell, StoreUCharAsElement.sizeA,
      undef_store_uchar, undef_store_integer.
    simpl undef_store_bytes.
    replace (x + lo * 1) with (x + lo) by ring.
    entailer!.
    unfold valid_object, valid_addr_range, aligned in *.
    rewrite Z.mod_1_r. lia.
Qed.

Lemma union_indexed_uchar_to_bytes : forall n x lo,
  indexed_undef_seg (UCharArray.undef_at x) lo (lo + Z.of_nat n) n |--
  “ (n = O)%nat \/ valid_addr_range (x + lo) (Z.of_nat n) ” &&
  undef_store_bytes (x + lo) n.
Proof.
  induction n as [|n IH]; intros x lo.
  - simpl. entailer!.
  - rewrite Nat2Z.inj_succ.
    replace (lo + Z.succ (Z.of_nat n)) with ((lo + 1) + Z.of_nat n) by lia.
    simpl indexed_undef_seg.
    sep_apply (IH x (lo + 1)).
    unfold UCharArray.undef_at, UCharArray.index_addr,
      StoreUCharAsElement.undef_cell, StoreUCharAsElement.sizeA,
      undef_store_uchar, undef_store_integer.
    simpl undef_store_bytes.
    replace (x + lo * 1) with (x + lo) by ring.
    replace (x + (lo + 1)) with (x + lo + 1) by ring.
    Intros.
    entailer!.
    right. unfold valid_object, valid_addr_range in *.
    destruct H as [Hz | Hr]; subst; simpl in *; lia.
Qed.

Lemma union_undef_integer_to_uchar_full : forall n align p,
  undef_store_integer n align p |-- UCharArray.undef_full p (Z.of_nat n).
Proof.
  intros n align p.
  unfold undef_store_integer, UCharArray.undef_full, indexed_undef_full.
  rewrite Nat2Z.id. Intros.
  pose proof (union_bytes_to_indexed_uchar n p 0) as Hbridge.
  replace (p + 0) with p in Hbridge by lia.
  replace (0 + Z.of_nat n) with (Z.of_nat n) in Hbridge by lia.
  apply Hbridge. unfold valid_object in *. tauto.
Qed.

Lemma union_uchar_full_to_undef_integer : forall n align p,
  (0 < n)%nat -> aligned align p ->
  UCharArray.undef_full p (Z.of_nat n) |-- undef_store_integer n align p.
Proof.
  intros n align p Hn Hp.
  unfold undef_store_integer, UCharArray.undef_full, indexed_undef_full.
  rewrite Nat2Z.id.
  pose proof (union_indexed_uchar_to_bytes n p 0) as Hbridge.
  replace (p + 0) with p in Hbridge by lia.
  replace (0 + Z.of_nat n) with (Z.of_nat n) in Hbridge by lia.
  sep_apply Hbridge. Intros.
  entailer!.
  unfold valid_object. destruct H as [Hz | Hr]; [lia | auto].
Qed.

Lemma union_undef_char_to_uchar_full : forall p,
  p # Char |->_ |-- UCharArray.undef_full p 1.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 1 1 p).
Qed.

Lemma union_uchar_full_to_undef_char : forall p,
  UCharArray.undef_full p 1 |-- p # Char |->_ .
Proof.
  intros p. apply (union_uchar_full_to_undef_integer 1 1 p); [lia | unfold aligned; apply Z.mod_1_r].
Qed.

Lemma union_undef_uchar_to_uchar_full : forall p,
  p # UChar |->_ |-- UCharArray.undef_full p 1.
Proof.
  intros. change (p # Char |->_ |-- UCharArray.undef_full p 1).
  apply union_undef_char_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_uchar : forall p,
  UCharArray.undef_full p 1 |-- p # UChar |->_ .
Proof.
  intros. change (UCharArray.undef_full p 1 |-- p # Char |->_).
  apply union_uchar_full_to_undef_char.
Qed.

Lemma union_undef_bool_to_uchar_full : forall p,
  p # Bool |->_ |-- UCharArray.undef_full p 1.
Proof.
  intros p. eapply derivable1_trans; [|apply union_undef_char_to_uchar_full].
  unfold poly_undef_store, undef_store_bool, undef_store_char, undef_store_integer.
  simpl. entailer!.
Qed.

Lemma union_uchar_full_to_undef_bool : forall p,
  UCharArray.undef_full p 1 |-- p # Bool |->_ .
Proof.
  intros p. eapply derivable1_trans; [apply union_uchar_full_to_undef_char|].
  unfold poly_undef_store, undef_store_bool, undef_store_char, undef_store_integer.
  simpl. entailer!.
Qed.

Lemma union_undef_short_to_uchar_full : forall p,
  p # Short |->_ |-- UCharArray.undef_full p 2.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 2 2 p).
Qed.

Lemma union_uchar_full_to_undef_short : forall p,
  aligned 2 p -> UCharArray.undef_full p 2 |-- p # Short |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 2 2 p); [lia | exact Hp].
Qed.

Lemma union_undef_ushort_to_uchar_full : forall p,
  p # UShort |->_ |-- UCharArray.undef_full p 2.
Proof.
  intros. change (p # Short |->_ |-- UCharArray.undef_full p 2).
  apply union_undef_short_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_ushort : forall p,
  aligned 2 p -> UCharArray.undef_full p 2 |-- p # UShort |->_ .
Proof.
  intros. change (UCharArray.undef_full p 2 |-- p # Short |->_).
  apply union_uchar_full_to_undef_short; auto.
Qed.

Lemma union_undef_int_to_uchar_full : forall p,
  p # Int |->_ |-- UCharArray.undef_full p 4.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 4 4 p).
Qed.

Lemma union_uchar_full_to_undef_int : forall p,
  aligned 4 p -> UCharArray.undef_full p 4 |-- p # Int |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 4 4 p); [lia | exact Hp].
Qed.

Lemma union_undef_uint_to_uchar_full : forall p,
  p # UInt |->_ |-- UCharArray.undef_full p 4.
Proof.
  intros. change (p # Int |->_ |-- UCharArray.undef_full p 4).
  apply union_undef_int_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_uint : forall p,
  aligned 4 p -> UCharArray.undef_full p 4 |-- p # UInt |->_ .
Proof.
  intros. change (UCharArray.undef_full p 4 |-- p # Int |->_).
  apply union_uchar_full_to_undef_int; auto.
Qed.

Lemma union_undef_float_to_uchar_full : forall p,
  p # Float |->_ |-- UCharArray.undef_full p 4.
Proof.
  intros. change (p # Int |->_ |-- UCharArray.undef_full p 4).
  apply union_undef_int_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_float : forall p,
  aligned 4 p -> UCharArray.undef_full p 4 |-- p # Float |->_ .
Proof.
  intros. change (UCharArray.undef_full p 4 |-- p # Int |->_).
  apply union_uchar_full_to_undef_int; auto.
Qed.

Lemma union_undef_int64_to_uchar_full : forall p,
  p # Int64 |->_ |-- UCharArray.undef_full p 8.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 8 4 p).
Qed.

Lemma union_uchar_full_to_undef_int64 : forall p,
  aligned 8 p -> UCharArray.undef_full p 8 |-- p # Int64 |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 8 4 p); [lia |].
  eapply union_aligned_weaken; try exact Hp; reflexivity || lia.
Qed.

Lemma union_undef_uint64_to_uchar_full : forall p,
  p # UInt64 |->_ |-- UCharArray.undef_full p 8.
Proof.
  intros. change (p # Int64 |->_ |-- UCharArray.undef_full p 8).
  apply union_undef_int64_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_uint64 : forall p,
  aligned 8 p -> UCharArray.undef_full p 8 |-- p # UInt64 |->_ .
Proof.
  intros. change (UCharArray.undef_full p 8 |-- p # Int64 |->_).
  apply union_uchar_full_to_undef_int64; auto.
Qed.

Lemma union_undef_double_to_uchar_full : forall p,
  p # Double |->_ |-- UCharArray.undef_full p 8.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 8 8 p).
Qed.

Lemma union_uchar_full_to_undef_double : forall p,
  aligned 8 p -> UCharArray.undef_full p 8 |-- p # Double |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 8 8 p); [lia | exact Hp].
Qed.

Lemma union_undef_ptr_to_uchar_full : forall p,
  p # Ptr |->_ |-- UCharArray.undef_full p ptr_size_Z.
Proof.
  intros p.
  unfold poly_undef_store, undef_store_ptr.
  unfold UCharArray.undef_full, indexed_undef_full.
  change (sizeof(PTR)) with ptr_size_Z.
  unfold ptr_size_Z. rewrite Nat2Z.id.
  Intros.
  pose proof (union_bytes_to_indexed_uchar ptr_size p 0) as Hbridge.
  replace (p + 0) with p in Hbridge by lia.
  replace (0 + Z.of_nat ptr_size) with (Z.of_nat ptr_size) in Hbridge by lia.
  apply Hbridge.
  unfold valid_object in *. tauto.
Qed.

Lemma union_uchar_full_to_undef_ptr : forall p,
  aligned ptr_align p ->
  UCharArray.undef_full p ptr_size_Z |-- p # Ptr |->_ .
Proof.
  intros p Hp.
  unfold poly_undef_store, undef_store_ptr.
  change (sizeof(PTR)) with ptr_size_Z.
  unfold UCharArray.undef_full, indexed_undef_full, ptr_size_Z.
  rewrite Nat2Z.id.
  pose proof (union_indexed_uchar_to_bytes ptr_size p 0) as Hbridge.
  replace (p + 0) with p in Hbridge by lia.
  replace (0 + Z.of_nat ptr_size) with (Z.of_nat ptr_size) in Hbridge by lia.
  sep_apply Hbridge. Intros.
  entailer!.
  unfold valid_object.
  destruct H as [Hz | Hr].
  - pose proof ptr_size_pos. rewrite Hz in H. simpl in H. lia.
  - auto.
Qed.

Ltac union_normalize_16byte_offsets p :=
  try (replace (p + 1 + 1) with (p + 2) by lia);
  try (replace (p + 2 + 1) with (p + 3) by lia);
  try (replace (p + 3 + 1) with (p + 4) by lia);
  try (replace (p + 4 + 1) with (p + 5) by lia);
  try (replace (p + 5 + 1) with (p + 6) by lia);
  try (replace (p + 6 + 1) with (p + 7) by lia);
  try (replace (p + 7 + 1) with (p + 8) by lia);
  try (replace (p + 8 + 1) with (p + 9) by lia);
  try (replace (p + 9 + 1) with (p + 10) by lia);
  try (replace (p + 10 + 1) with (p + 11) by lia);
  try (replace (p + 11 + 1) with (p + 12) by lia);
  try (replace (p + 12 + 1) with (p + 13) by lia);
  try (replace (p + 13 + 1) with (p + 14) by lia);
  try (replace (p + 14 + 1) with (p + 15) by lia).

Lemma union_undef_int128_to_uchar_full : forall p,
  p # Int128 |->_ |-- UCharArray.undef_full p 16.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 16 4 p).
Qed.

Lemma union_uchar_full_to_undef_int128 : forall p,
  aligned 16 p -> UCharArray.undef_full p 16 |-- p # Int128 |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 16 4 p); [lia |].
  eapply union_aligned_weaken; try exact Hp; reflexivity || lia.
Qed.

Lemma union_undef_uint128_to_uchar_full : forall p,
  p # UInt128 |->_ |-- UCharArray.undef_full p 16.
Proof.
  intros. change (p # Int128 |->_ |-- UCharArray.undef_full p 16).
  apply union_undef_int128_to_uchar_full.
Qed.

Lemma union_uchar_full_to_undef_uint128 : forall p,
  aligned 16 p -> UCharArray.undef_full p 16 |-- p # UInt128 |->_ .
Proof.
  intros. change (UCharArray.undef_full p 16 |-- p # Int128 |->_).
  apply union_uchar_full_to_undef_int128; auto.
Qed.

Lemma union_undef_long_double_to_uchar_full : forall p,
  p # LongDouble |->_ |-- UCharArray.undef_full p 16.
Proof.
  intros p. apply (union_undef_integer_to_uchar_full 16 8 p).
Qed.

Lemma union_uchar_full_to_undef_long_double : forall p,
  aligned 16 p -> UCharArray.undef_full p 16 |-- p # LongDouble |->_ .
Proof.
  intros p Hp. apply (union_uchar_full_to_undef_integer 16 8 p); [lia |].
  eapply union_aligned_weaken; try exact Hp; reflexivity || lia.
Qed.

(** Lift an element-level byte representation bridge to arrays.  Generated
    record definitions instantiate this functor for array-valued union
    members; the induction remains in the reusable Rocq library. *)
Module ArrayUndefByteBridge (EC : ELEMENT_CELL).
  Module EA := ArrayLib EC.
  Import EC.

  Lemma undef_full_one : forall x,
    EA.undef_full x 1 --||-- undef_cell x.
  Proof.
    intros.
    unfold EA.undef_full, indexed_undef_full,
      EA.undef_at, EA.index_addr.
    simpl.
    replace (x + 0) with x by lia.
    split; entailer!.
  Qed.

  Lemma undef_full_nat_to_uchar_full :
    (forall p, undef_cell p |-- UCharArray.undef_full p sizeA) ->
    forall p n,
      EA.undef_full p (Z.of_nat n) |--
      UCharArray.undef_full p (Z.of_nat n * sizeA).
  Proof.
    intros Helem p n.
    revert p.
    induction n as [| n IH]; intros p.
    - simpl. rewrite EA.undef_full_empty, UCharArray.undef_full_empty.
      entailer!.
    - rewrite Nat2Z.inj_succ.
      sep_apply (EA.undef_full_split_to_undef_full
        p 1 (Z.of_nat n + 1) ltac:(lia)).
      rewrite undef_full_one.
      sep_apply Helem.
      destruct (Z_le_gt_dec 0 sizeA) as [Hnonneg | Hneg].
      2: { sep_apply (UCharArray.undef_full_length_range p sizeA). Intros. entailer!. }
      replace (p + 1 * sizeA) with (p + sizeA) by lia.
      replace (Z.of_nat n + 1 - 1) with (Z.of_nat n) by lia.
      sep_apply (IH (p + sizeA)).
      replace (p + sizeA) with (p + sizeA * 1) by lia.
      rewrite derivable1_sepcon_comm.
      pose proof (UCharArray.undef_full_merge_to_undef_full
        p sizeA ((Z.of_nat n + 1) * sizeA) ltac:(
          nia)) as Hmerge.
      replace ((Z.of_nat n + 1) * sizeA - sizeA)
        with (Z.of_nat n * sizeA) in Hmerge by ring.
      sep_apply Hmerge.
      entailer!.
  Qed.

  Lemma uchar_full_to_undef_full_nat : forall alignA,
    0 < alignA ->
    sizeA mod alignA = 0 ->
    (forall p, aligned alignA p ->
      UCharArray.undef_full p sizeA |-- undef_cell p) ->
    forall p n,
      aligned alignA p ->
      UCharArray.undef_full p (Z.of_nat n * sizeA) |--
      EA.undef_full p (Z.of_nat n).
  Proof.
    intros alignA Halign Hsize Helem p n.
    revert p.
    induction n as [| n IH]; intros p Hp.
    - simpl. rewrite EA.undef_full_empty, UCharArray.undef_full_empty.
      entailer!.
    - rewrite Nat2Z.inj_succ.
      destruct (Z_le_gt_dec 0 sizeA) as [Hnonneg | Hneg].
      2: { sep_apply (UCharArray.undef_full_length_range p (Z.succ (Z.of_nat n) * sizeA)). Intros. entailer!.
           exfalso. apply H. apply Z.compare_gt_iff. nia. }
      sep_apply (UCharArray.undef_full_split_to_undef_full
        p sizeA ((Z.of_nat n + 1) * sizeA) ltac:(
          nia)).
      sep_apply (Helem p Hp).
      replace (p + sizeA * 1) with (p + sizeA) by lia.
      replace ((Z.of_nat n + 1) * sizeA - sizeA)
        with (Z.of_nat n * sizeA) by ring.
      sep_apply (IH (p + sizeA) ltac:(
        apply union_aligned_add_stride; assumption)).
      rewrite <- undef_full_one.
      replace (p + sizeA) with (p + 1 * sizeA) by lia.
      rewrite derivable1_sepcon_comm.
      pose proof (EA.undef_full_merge_to_undef_full
        p 1 (Z.of_nat n + 1) ltac:(lia)) as Hmerge.
      replace (Z.of_nat n + 1 - 1) with (Z.of_nat n) in Hmerge by lia.
      sep_apply Hmerge.
      entailer!.
  Qed.

  Lemma undef_full_to_uchar_full :
    (forall p, undef_cell p |-- UCharArray.undef_full p sizeA) ->
    forall p n,
      0 <= n ->
      EA.undef_full p n |-- UCharArray.undef_full p (n * sizeA).
  Proof.
    intros Helem p n Hn.
    replace n with (Z.of_nat (Z.to_nat n)) by lia.
    apply undef_full_nat_to_uchar_full; exact Helem.
  Qed.

  Lemma uchar_full_to_undef_full : forall alignA,
    0 < alignA ->
    sizeA mod alignA = 0 ->
    (forall p, aligned alignA p ->
      UCharArray.undef_full p sizeA |-- undef_cell p) ->
    forall p n,
      0 <= n -> aligned alignA p ->
      UCharArray.undef_full p (n * sizeA) |-- EA.undef_full p n.
  Proof.
    intros alignA Halign Hsize Helem p n Hn Hp.
    replace n with (Z.of_nat (Z.to_nat n)) by lia.
    apply (uchar_full_to_undef_full_nat
      alignA Halign Hsize Helem p (Z.to_nat n) Hp).
  Qed.
End ArrayUndefByteBridge.

(** Gallina-parameterized record arrays.  Unlike the [ELEMENT_CELL] functor,
    these definitions can be instantiated by a record predicate with a local
    [CEnv] argument.  The storage definitions carry no layout facts: callers
    supply only the pointwise laws needed by each theorem. *)
Module GenericRecordArray.
Include GenericArrayLib.

Section ByteBridge.
  Variable sizeA : Z.
  Variable undef_cell : addr -> Assertion.
  Hypothesis Hsize : 0 <= sizeA.

  Lemma indexed_undef_nat_to_uchar_full :
    (forall p, undef_cell p |-- UCharArray.undef_full p sizeA) ->
    forall n x lo,
      indexed_undef_seg (undef_at sizeA undef_cell x) lo (lo + Z.of_nat n) n |--
      UCharArray.undef_full (x + lo * sizeA) (Z.of_nat n * sizeA).
  Proof.
    intros Helem n. induction n as [| n IH]; intros x lo.
    - simpl. rewrite UCharArray.undef_full_empty. entailer!.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1) by lia.
      replace (lo + (Z.of_nat n + 1)) with ((lo + 1) + Z.of_nat n) by lia.
      simpl indexed_undef_seg.
      sep_apply (IH x (lo + 1)).
      unfold undef_at, index_addr. sep_apply Helem.
      replace (x + (lo + 1) * sizeA) with (x + lo * sizeA + sizeA * 1) by ring.
      pose proof (UCharArray.undef_full_merge_to_undef_full
        (x + lo * sizeA) sizeA ((Z.of_nat n + 1) * sizeA) ltac:(nia)) as Hmerge.
      replace ((Z.of_nat n + 1) * sizeA - sizeA) with
        (Z.of_nat n * sizeA) in Hmerge by ring.
      sep_apply Hmerge. entailer!.
  Qed.

  Lemma undef_full_to_uchar_full :
    (forall p, undef_cell p |-- UCharArray.undef_full p sizeA) ->
    forall p n, 0 <= n ->
      undef_full sizeA undef_cell p n |-- UCharArray.undef_full p (n * sizeA).
  Proof.
    intros Helem p n Hn.
    unfold undef_full, indexed_undef_full.
    pose proof (indexed_undef_nat_to_uchar_full Helem (Z.to_nat n) p 0) as H.
    rewrite Z2Nat.id in H by lia.
    replace (0 + n) with n in H by lia.
    replace (p + 0 * sizeA) with p in H by ring.
    exact H.
  Qed.

  Lemma uchar_full_to_indexed_undef_nat : forall alignA,
    0 < alignA -> sizeA mod alignA = 0 ->
    (forall p, aligned alignA p -> UCharArray.undef_full p sizeA |-- undef_cell p) ->
    forall n x lo, aligned alignA (x + lo * sizeA) ->
      UCharArray.undef_full (x + lo * sizeA) (Z.of_nat n * sizeA) |--
      indexed_undef_seg (undef_at sizeA undef_cell x) lo (lo + Z.of_nat n) n.
  Proof.
    intros alignA Halign Hstride Helem n.
    induction n as [| n IH]; intros x lo Hp.
    - simpl. rewrite UCharArray.undef_full_empty. entailer!.
    - rewrite Nat2Z.inj_succ.
      replace (Z.succ (Z.of_nat n)) with (Z.of_nat n + 1) by lia.
      sep_apply (UCharArray.undef_full_split_to_undef_full
        (x + lo * sizeA) sizeA ((Z.of_nat n + 1) * sizeA) ltac:(nia)).
      sep_apply (Helem (x + lo * sizeA) Hp).
      replace ((Z.of_nat n + 1) * sizeA - sizeA) with (Z.of_nat n * sizeA) by ring.
      replace (x + lo * sizeA + sizeA * 1) with (x + (lo + 1) * sizeA) by ring.
      assert (Hnext : aligned alignA (x + (lo + 1) * sizeA)).
      { replace (x + (lo + 1) * sizeA) with (x + lo * sizeA + sizeA) by ring.
        apply union_aligned_add_stride; assumption. }
      sep_apply (IH x (lo + 1) Hnext).
      replace (lo + (Z.of_nat n + 1)) with ((lo + 1) + Z.of_nat n) by lia.
      simpl indexed_undef_seg. unfold undef_at, index_addr. entailer!.
  Qed.

  Lemma uchar_full_to_undef_full : forall alignA,
    0 < alignA -> sizeA mod alignA = 0 ->
    (forall p, aligned alignA p -> UCharArray.undef_full p sizeA |-- undef_cell p) ->
    forall p n, 0 <= n -> aligned alignA p ->
      UCharArray.undef_full p (n * sizeA) |-- undef_full sizeA undef_cell p n.
  Proof.
    intros alignA Halign Hstride Helem p n Hn Hp.
    unfold undef_full, indexed_undef_full.
    pose proof (uchar_full_to_indexed_undef_nat alignA Halign Hstride Helem
      (Z.to_nat n) p 0) as H.
    rewrite Z2Nat.id in H by lia.
    replace (0 + n) with n in H by lia.
    replace (p + 0 * sizeA) with p in H by ring.
    apply H; exact Hp.
  Qed.
End ByteBridge.
End GenericRecordArray.

Module StoreShortAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_short.
  Definition undef_cell := undef_store_short.
  Definition sizeA := sizeof(SHORT).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_short_undef_store_short.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_short_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_short_align.
  Qed.


End StoreShortAsElement.

Lemma StoreShortAsElement_sizeA_eq : StoreShortAsElement.sizeA = 2.
Proof. unfold StoreShortAsElement.sizeA; lia. Qed.

Module ShortArray := ArrayLib (StoreShortAsElement).

Module StoreUShortAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_ushort.
  Definition undef_cell := undef_store_ushort.
  Definition sizeA := sizeof(USHORT).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_ushort_undef_store_ushort.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_ushort_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_ushort_align.
  Qed.


End StoreUShortAsElement.

Lemma StoreUShortAsElement_sizeA_eq : StoreUShortAsElement.sizeA = 2.
Proof. unfold StoreUShortAsElement.sizeA; lia. Qed.

Module UShortArray := ArrayLib (StoreUShortAsElement).

Module StoreIntAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_int.
  Definition undef_cell := undef_store_int.
  Definition sizeA := sizeof(INT).
  Definition storeA (x i: addr) (a: Z): Assertion :=
    cell (x + i * sizeA) a.
  Definition undefstoreA (x i: addr): Assertion :=
    undef_cell (x + i * sizeA).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_int_undef_store_int.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    eapply derivable1_trans.
    - apply store_int_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_int_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreIntAsElement.

Lemma StoreIntAsElement_sizeA_eq : StoreIntAsElement.sizeA = 4.
Proof. unfold StoreIntAsElement.sizeA; lia. Qed.

Module IntArray := ArrayLib (StoreIntAsElement).

Lemma IntArray_at_store : forall x n a,
  IntArray.at_ x n a --||--
  (x + n * sizeof(INT)) # Int |-> a.
Proof.
  intros.
  unfold IntArray.at_, IntArray.index_addr,
         StoreIntAsElement.cell, StoreIntAsElement.sizeA.
  reflexivity.
Qed.

Lemma IntArray_undef_at_store : forall x n,
  IntArray.undef_at x n --||--
  (x + n * sizeof(INT)) # Int |->_.
Proof.
  intros.
  unfold IntArray.undef_at, IntArray.index_addr,
         StoreIntAsElement.undef_cell, StoreIntAsElement.sizeA.
  reflexivity.
Qed.

Lemma IntArray_full_split_to_missing_i_store : forall x n m (l : list Z) a,
  0 <= n < m ->
  IntArray.full x m l |--
    (x + n * sizeof(INT)) # Int |-> Znth n l a **
    IntArray.missing_i x n 0 m l.
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |-> Znth n l a)
    with (IntArray.at_ x n (Znth n l a)).
  apply IntArray.full_split_to_missing_i; auto.
Qed.

Lemma IntArray_seg_split_to_missing_i_store : forall x lo n m (l : list Z) a,
  lo <= n < m ->
  IntArray.seg x lo m l |--
    (x + n * sizeof(INT)) # Int |-> Znth (n - lo) l a **
    IntArray.missing_i x n lo m l.
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |-> Znth (n - lo) l a)
    with (IntArray.at_ x n (Znth (n - lo) l a)).
  apply IntArray.seg_split_to_missing_i; auto.
Qed.

Lemma IntArray_missing_i_merge_to_full_store : forall x n m a (l : list Z),
  0 <= n < m ->
  (x + n * sizeof(INT)) # Int |-> a **
  IntArray.missing_i x n 0 m l |--
    IntArray.full x m (replace_Znth n a l).
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |-> a)
    with (IntArray.at_ x n a).
  apply IntArray.missing_i_merge_to_full; auto.
Qed.

Lemma IntArray_missing_i_merge_to_seg_store : forall x lo n m a (l : list Z),
  lo <= n < m ->
  (x + n * sizeof(INT)) # Int |-> a **
  IntArray.missing_i x n lo m l |--
    IntArray.seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |-> a)
    with (IntArray.at_ x n a).
  apply IntArray.missing_i_merge_to_seg; auto.
Qed.

Lemma IntArray_missing_i_shape_merge_to_full_shape_store : forall x n m a,
  0 <= n < m ->
  (x + n * sizeof(INT)) # Int |-> a **
  IntArray.missing_i_shape x n 0 m |--
    IntArray.full_shape x m.
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |-> a)
    with (IntArray.at_ x n a).
  apply IntArray.missing_i_shape_merge_to_full_shape; auto.
Qed.

Lemma IntArray_undef_missing_i_merge_to_undef_full_store : forall x n m,
  0 <= n < m ->
  (x + n * sizeof(INT)) # Int |->_ **
  IntArray.undef_missing_i x n 0 m |--
    IntArray.undef_full x m.
Proof.
  intros.
  change ((x + n * sizeof(INT)) # Int |->_)
    with (IntArray.undef_at x n).
  apply IntArray.undef_missing_i_merge_to_undef_full; auto.
Qed.

Module StoreUIntAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_uint.
  Definition undef_cell := undef_store_uint.
  Definition sizeA := sizeof(UINT).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_uint_undef_store_uint.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    eapply derivable1_trans.
    - apply store_uint_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_uint_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreUIntAsElement.

Lemma StoreUIntAsElement_sizeA_eq : StoreUIntAsElement.sizeA = 4.
Proof. unfold StoreUIntAsElement.sizeA; lia. Qed.

Module UIntArray := ArrayLib (StoreUIntAsElement).

Lemma UIntArray_at_store : forall x n a,
  UIntArray.at_ x n a --||--
  (x + n * sizeof(UINT)) # UInt |-> a.
Proof.
  intros.
  unfold UIntArray.at_, UIntArray.index_addr,
         StoreUIntAsElement.cell, StoreUIntAsElement.sizeA.
  reflexivity.
Qed.

Lemma UIntArray_undef_at_store : forall x n,
  UIntArray.undef_at x n --||--
  (x + n * sizeof(UINT)) # UInt |->_.
Proof.
  intros.
  unfold UIntArray.undef_at, UIntArray.index_addr,
         StoreUIntAsElement.undef_cell, StoreUIntAsElement.sizeA.
  reflexivity.
Qed.

Lemma UIntArray_full_split_to_missing_i_store : forall x n m (l : list Z) a,
  0 <= n < m ->
  UIntArray.full x m l |--
    (x + n * sizeof(UINT)) # UInt |-> Znth n l a **
    UIntArray.missing_i x n 0 m l.
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |-> Znth n l a)
    with (UIntArray.at_ x n (Znth n l a)).
  apply UIntArray.full_split_to_missing_i; auto.
Qed.

Lemma UIntArray_seg_split_to_missing_i_store : forall x lo n m (l : list Z) a,
  lo <= n < m ->
  UIntArray.seg x lo m l |--
    (x + n * sizeof(UINT)) # UInt |-> Znth (n - lo) l a **
    UIntArray.missing_i x n lo m l.
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |-> Znth (n - lo) l a)
    with (UIntArray.at_ x n (Znth (n - lo) l a)).
  apply UIntArray.seg_split_to_missing_i; auto.
Qed.

Lemma UIntArray_missing_i_merge_to_full_store : forall x n m a (l : list Z),
  0 <= n < m ->
  (x + n * sizeof(UINT)) # UInt |-> a **
  UIntArray.missing_i x n 0 m l |--
    UIntArray.full x m (replace_Znth n a l).
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |-> a)
    with (UIntArray.at_ x n a).
  apply UIntArray.missing_i_merge_to_full; auto.
Qed.

Lemma UIntArray_missing_i_merge_to_seg_store : forall x lo n m a (l : list Z),
  lo <= n < m ->
  (x + n * sizeof(UINT)) # UInt |-> a **
  UIntArray.missing_i x n lo m l |--
    UIntArray.seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |-> a)
    with (UIntArray.at_ x n a).
  apply UIntArray.missing_i_merge_to_seg; auto.
Qed.

Lemma UIntArray_missing_i_shape_merge_to_full_shape_store : forall x n m a,
  0 <= n < m ->
  (x + n * sizeof(UINT)) # UInt |-> a **
  UIntArray.missing_i_shape x n 0 m |--
    UIntArray.full_shape x m.
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |-> a)
    with (UIntArray.at_ x n a).
  apply UIntArray.missing_i_shape_merge_to_full_shape; auto.
Qed.

Lemma UIntArray_undef_missing_i_merge_to_undef_full_store : forall x n m,
  0 <= n < m ->
  (x + n * sizeof(UINT)) # UInt |->_ **
  UIntArray.undef_missing_i x n 0 m |--
    UIntArray.undef_full x m.
Proof.
  intros.
  change ((x + n * sizeof(UINT)) # UInt |->_)
    with (UIntArray.undef_at x n).
  apply UIntArray.undef_missing_i_merge_to_undef_full; auto.
Qed.

Module StoreInt64AsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_int64.
  Definition undef_cell := undef_store_int64.
  Definition sizeA := sizeof(INT64).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_int64_undef_store_int64.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    eapply derivable1_trans.
    - apply store_int64_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_int64_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreInt64AsElement.

Lemma StoreInt64AsElement_sizeA_eq : StoreInt64AsElement.sizeA = 8.
Proof. unfold StoreInt64AsElement.sizeA; lia. Qed.

Module Int64Array := ArrayLib (StoreInt64AsElement).

Module StoreUInt64AsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_uint64.
  Definition undef_cell := undef_store_uint64.
  Definition sizeA := sizeof(UINT64).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_uint64_undef_store_uint64.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    eapply derivable1_trans.
    - apply store_uint64_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_uint64_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreUInt64AsElement.

Lemma StoreUInt64AsElement_sizeA_eq : StoreUInt64AsElement.sizeA = 8.
Proof. unfold StoreUInt64AsElement.sizeA; lia. Qed.

Module UInt64Array := ArrayLib (StoreUInt64AsElement).

Module StoreInt128AsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_int128.
  Definition undef_cell := undef_store_int128.
  Definition sizeA := sizeof(INT128).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_int128_undef_store_int128.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_int128_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_int128_align.
  Qed.


End StoreInt128AsElement.

Lemma StoreInt128AsElement_sizeA_eq : StoreInt128AsElement.sizeA = 16.
Proof. unfold StoreInt128AsElement.sizeA; lia. Qed.

Module Int128Array := ArrayLib (StoreInt128AsElement).

Module StoreUInt128AsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_uint128.
  Definition undef_cell := undef_store_uint128.
  Definition sizeA := sizeof(UINT128).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_uint128_undef_store_uint128.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_uint128_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_uint128_align.
  Qed.


End StoreUInt128AsElement.

Lemma StoreUInt128AsElement_sizeA_eq : StoreUInt128AsElement.sizeA = 16.
Proof. unfold StoreUInt128AsElement.sizeA; lia. Qed.

Module UInt128Array := ArrayLib (StoreUInt128AsElement).

Module StorePtrAsElement <: ELEMENT_CELL.
  Definition A := Z.
  Definition cell := store_ptr.
  Definition undef_cell := undef_store_ptr.
  Definition sizeA := sizeof(PTR).
  Definition storeA (x i: addr) (a: Z): Assertion :=
    cell (x + i * sizeA) a.
  Definition undefstoreA (x i: addr): Assertion :=
    undef_cell (x + i * sizeA).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_ptr_undef_store_ptr.
  Qed.

  Lemma cell_to_align : forall x a, cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_ptr_align.
  Qed.

  Lemma undef_cell_to_align : forall x, undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_ptr_align.
  Qed.


End StorePtrAsElement.

Lemma StorePtrAsElement_sizeA_eq : StorePtrAsElement.sizeA = ptr_size_Z.
Proof. reflexivity. Qed.

Module PtrArray := ArrayLib (StorePtrAsElement).

Lemma PtrArray_at_store : forall x n a,
  PtrArray.at_ x n a --||--
  (x + n * ptr_size_Z) # Ptr |-> a.
Proof.
  intros.
  unfold PtrArray.at_, PtrArray.index_addr,
         StorePtrAsElement.cell, StorePtrAsElement.sizeA.
  reflexivity.
Qed.

Lemma PtrArray_undef_at_store : forall x n,
  PtrArray.undef_at x n --||--
  (x + n * ptr_size_Z) # Ptr |->_.
Proof.
  intros.
  unfold PtrArray.undef_at, PtrArray.index_addr,
         StorePtrAsElement.undef_cell, StorePtrAsElement.sizeA.
  reflexivity.
Qed.

Lemma PtrArray_undef_full_split_to_undef_missing_i_store : forall x n m,
  0 <= n < m ->
  PtrArray.undef_full x m |--
    (x + n * ptr_size_Z) # Ptr |->_ **
    PtrArray.undef_missing_i x n 0 m.
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |->_)
    with (PtrArray.undef_at x n).
  apply PtrArray.undef_full_split_to_undef_missing_i; auto.
Qed.

Lemma PtrArray_full_split_to_missing_i_storeA : forall x n m (l : list Z) a,
  0 <= n < m ->
  PtrArray.full x m l |--
    StorePtrAsElement.storeA x n (Znth n l a) **
    PtrArray.missing_i x n 0 m l.
Proof.
  intros.
  change (StorePtrAsElement.storeA x n (Znth n l a))
    with (PtrArray.at_ x n (Znth n l a)).
  apply PtrArray.full_split_to_missing_i; auto.
Qed.

Lemma PtrArray_full_split_to_missing_i_store : forall x n m (l : list Z) a,
  0 <= n < m ->
  PtrArray.full x m l |--
    (x + n * ptr_size_Z) # Ptr |-> Znth n l a **
    PtrArray.missing_i x n 0 m l.
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |-> Znth n l a)
    with (PtrArray.at_ x n (Znth n l a)).
  apply PtrArray.full_split_to_missing_i; auto.
Qed.

Lemma PtrArray_seg_split_to_missing_i_storeA : forall x lo n m (l : list Z) a,
  lo <= n < m ->
  PtrArray.seg x lo m l |--
    StorePtrAsElement.storeA x n (Znth (n - lo) l a) **
    PtrArray.missing_i x n lo m l.
Proof.
  intros.
  change (StorePtrAsElement.storeA x n (Znth (n - lo) l a))
    with (PtrArray.at_ x n (Znth (n - lo) l a)).
  apply PtrArray.seg_split_to_missing_i; auto.
Qed.

Lemma PtrArray_seg_split_to_missing_i_store : forall x lo n m (l : list Z) a,
  lo <= n < m ->
  PtrArray.seg x lo m l |--
    (x + n * ptr_size_Z) # Ptr |-> Znth (n - lo) l a **
    PtrArray.missing_i x n lo m l.
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |-> Znth (n - lo) l a)
    with (PtrArray.at_ x n (Znth (n - lo) l a)).
  apply PtrArray.seg_split_to_missing_i; auto.
Qed.

Lemma PtrArray_missing_i_merge_to_full_storeA : forall x n m a (l : list Z),
  0 <= n < m ->
  StorePtrAsElement.storeA x n a **
  PtrArray.missing_i x n 0 m l |--
    PtrArray.full x m (replace_Znth n a l).
Proof.
  intros.
  change (StorePtrAsElement.storeA x n a)
    with (PtrArray.at_ x n a).
  apply PtrArray.missing_i_merge_to_full; auto.
Qed.

Lemma PtrArray_missing_i_merge_to_full_store : forall x n m a (l : list Z),
  0 <= n < m ->
  (x + n * ptr_size_Z) # Ptr |-> a **
  PtrArray.missing_i x n 0 m l |--
    PtrArray.full x m (replace_Znth n a l).
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |-> a)
    with (PtrArray.at_ x n a).
  apply PtrArray.missing_i_merge_to_full; auto.
Qed.

Lemma PtrArray_missing_i_merge_to_seg_storeA : forall x lo n m a (l : list Z),
  lo <= n < m ->
  StorePtrAsElement.storeA x n a **
  PtrArray.missing_i x n lo m l |--
    PtrArray.seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  change (StorePtrAsElement.storeA x n a)
    with (PtrArray.at_ x n a).
  apply PtrArray.missing_i_merge_to_seg; auto.
Qed.

Lemma PtrArray_missing_i_merge_to_seg_store : forall x lo n m a (l : list Z),
  lo <= n < m ->
  (x + n * ptr_size_Z) # Ptr |-> a **
  PtrArray.missing_i x n lo m l |--
    PtrArray.seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |-> a)
    with (PtrArray.at_ x n a).
  apply PtrArray.missing_i_merge_to_seg; auto.
Qed.

Lemma PtrArray_undef_missing_i_merge_to_undef_full_store : forall x n m,
  0 <= n < m ->
  (x + n * ptr_size_Z) # Ptr |->_ **
  PtrArray.undef_missing_i x n 0 m |--
    PtrArray.undef_full x m.
Proof.
  intros.
  change ((x + n * ptr_size_Z) # Ptr |->_)
    with (PtrArray.undef_at x n).
  apply PtrArray.undef_missing_i_merge_to_undef_full; auto.
Qed.

Module StoreFloatAsElement <: ELEMENT_CELL.
  Definition A := fp32.
  Definition cell := store_float.
  Definition undef_cell := undef_store_float.
  Definition sizeA := sizeof(FLOAT).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_float_undef_store_float.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_float_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_float_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreFloatAsElement.

Lemma StoreFloatAsElement_sizeA_eq : StoreFloatAsElement.sizeA = 4.
Proof. unfold StoreFloatAsElement.sizeA; lia. Qed.

Module FloatArray := ArrayLib (StoreFloatAsElement).

Module StoreDoubleAsElement <: ELEMENT_CELL.
  Definition A := fp64.
  Definition cell := store_double.
  Definition undef_cell := undef_store_double.
  Definition sizeA := sizeof(DOUBLE).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_double_undef_store_double.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_double_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    eapply derivable1_trans.
    - apply undef_store_double_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreDoubleAsElement.

Lemma StoreDoubleAsElement_sizeA_eq : StoreDoubleAsElement.sizeA = 8.
Proof. unfold StoreDoubleAsElement.sizeA; lia. Qed.

Module DoubleArray := ArrayLib (StoreDoubleAsElement).

Module StoreLongDoubleAsElement <: ELEMENT_CELL.
  Definition A := fp128.
  Definition cell := store_long_double.
  Definition undef_cell := undef_store_long_double.
  Definition sizeA := sizeof(LONGDOUBLE).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_long_double_undef_store_long_double.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_long_double_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA.
    apply undef_store_long_double_align.
  Qed.


End StoreLongDoubleAsElement.

Lemma StoreLongDoubleAsElement_sizeA_eq : StoreLongDoubleAsElement.sizeA = 16.
Proof. unfold StoreLongDoubleAsElement.sizeA; lia. Qed.

Module LongDoubleArray := ArrayLib (StoreLongDoubleAsElement).

Module StoreFiniteFloatAsElement <: ELEMENT_CELL.
  Definition A := fp32.
  Definition cell := store_finite_float.
  Definition undef_cell := undef_store_finite_float.
  Definition sizeA := sizeof(FLOAT).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_finite_float_undef_store_finite_float.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_finite_float_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA, undef_store_finite_float.
    eapply derivable1_trans.
    - apply undef_store_float_align4.
    - replace 4 with (4 * 1) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreFiniteFloatAsElement.

Lemma StoreFiniteFloatAsElement_sizeA_eq :
  StoreFiniteFloatAsElement.sizeA = 4.
Proof. unfold StoreFiniteFloatAsElement.sizeA; lia. Qed.

Module FiniteFloatArray := ArrayLib (StoreFiniteFloatAsElement).

Module StoreFiniteDoubleAsElement <: ELEMENT_CELL.
  Definition A := fp64.
  Definition cell := store_finite_double.
  Definition undef_cell := undef_store_finite_double.
  Definition sizeA := sizeof(DOUBLE).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_finite_double_undef_store_finite_double.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_finite_double_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA, undef_store_finite_double.
    eapply derivable1_trans.
    - apply undef_store_double_align4.
    - replace 8 with (4 * 2) by lia.
      apply store_align4_to_store_align.
  Qed.


End StoreFiniteDoubleAsElement.

Lemma StoreFiniteDoubleAsElement_sizeA_eq :
  StoreFiniteDoubleAsElement.sizeA = 8.
Proof. unfold StoreFiniteDoubleAsElement.sizeA; lia. Qed.

Module FiniteDoubleArray := ArrayLib (StoreFiniteDoubleAsElement).

Module StoreFiniteLongDoubleAsElement <: ELEMENT_CELL.
  Definition A := fp128.
  Definition cell := store_finite_long_double.
  Definition undef_cell := undef_store_finite_long_double.
  Definition sizeA := sizeof(LONGDOUBLE).

  Lemma cell_to_undef : forall x a,
    cell x a |-- undef_cell x.
  Proof.
    intros.
    apply store_finite_long_double_undef_store_finite_long_double.
  Qed.

  Lemma cell_to_align : forall x a,
    cell x a |-- store_align_n sizeA.
  Proof.
    intros.
    unfold cell, sizeA.
    apply store_finite_long_double_align.
  Qed.

  Lemma undef_cell_to_align : forall x,
    undef_cell x |-- store_align_n sizeA.
  Proof.
    intros.
    unfold undef_cell, sizeA, undef_store_finite_long_double.
    apply undef_store_long_double_align.
  Qed.


End StoreFiniteLongDoubleAsElement.

Lemma StoreFiniteLongDoubleAsElement_sizeA_eq :
  StoreFiniteLongDoubleAsElement.sizeA = 16.
Proof. unfold StoreFiniteLongDoubleAsElement.sizeA; lia. Qed.

Module FiniteLongDoubleArray := ArrayLib (StoreFiniteLongDoubleAsElement).

End ArrayLibSig.
