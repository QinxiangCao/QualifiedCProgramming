From Stdlib Require Import Vector.
From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.klibc_qsort Require Import qsort_lib sort_jobs_def.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition job_word_at (bytes : list Z) (i : Z) : Z :=
  Znth i bytes 0 * 16777216 + Znth (i + 1) bytes 0 * 65536 +
  Znth (i + 2) bytes 0 * 256 + Znth (i + 3) bytes 0.

Definition job_repr (bytes : list Z) (job : RecordJob) : Prop :=
  Job_priority job = job_word_at bytes 0 /\
  Job_id job = job_word_at bytes 4 /\
  (forall i, 0 <= i < 8 -> 0 <= Znth i bytes 0 <= 255).

Definition job_le (a b : RecordJob) : Prop := Job_priority b <= Job_priority a.

Definition compare_job (a b : RecordJob) : Z :=
  if Z.ltb (Job_priority a) (Job_priority b) then 1
  else if Z.ltb (Job_priority b) (Job_priority a) then -1 else 0.

(* The byte view uses the field offsets of the verified C layout. *)
Definition job_layout : Prop :=
  forall p : Z, &(p # "Job" ->ₛ "priority") = p /\ &(p # "Job" ->ₛ "id") = p + 4.

Import VectorNotations.
Import ListNotations.

Local Lemma job_merge_word b0 b1 b2 b3 v :
  0 <= b0 <= 255 -> 0 <= b1 <= 255 -> 0 <= b2 <= 255 -> 0 <= b3 <= 255 ->
  0 <= v < 4294967296 ->
  (merge_n_bytes [b0; b1; b2; b3]%vector v <->
   v = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3).
Proof.
  intros.
  change (v mod 4294967296 =
    b0 mod 256 * 16777216 + (b1 mod 256 * 65536 +
    (b2 mod 256 * 256 + (b3 mod 256 * 1 + 0))) <->
    v = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3).
  repeat rewrite Z.mod_small by lia.
  lia.
Qed.

Local Lemma job_uint_four p v :
  p # UInt |-> v --||--
  EX b0 b1 b2 b3 : Z,
    “ aligned_4 p /\ v = b0 * 16777216 + b1 * 65536 + b2 * 256 + b3 /\
      0 <= b0 <= 255 /\ 0 <= b1 <= 255 /\ 0 <= b2 <= 255 /\ 0 <= b3 <= 255 ” &&
    UCharArray.full p 4 [b0; b1; b2; b3].
Proof.
  change (store_uinteger 4 4 p v) with (p # UInt |-> v).
  unfold store_uinteger.
  rewrite (store_number_as_uchar_bytes 4 4 (valid_unsigned_value 4) p v ltac:(lia)).
  rewrite byte_vector_ex_equiv.
  cbn [byte_vector_ex].
  split; Intros b0 b1 b2 b3; Exists b0 b1 b2 b3; rewrite uchar_four.
  - cbn [store_bytes_as].
    cbv [Vector.hd Vector.tl Vector.caseS].
    prop_apply (store_uchar_range p b0). Intros.
    prop_apply (store_uchar_range (p + 1) b1). Intros.
    prop_apply (store_uchar_range (p + 1 + 1) b2). Intros.
    prop_apply (store_uchar_range (p + 1 + 1 + 1) b3). Intros.
    change (valid_unsigned_value 4 v) with (0 <= v < 4294967296) in H.
    destruct H as [Hmerge [Hrange Halign]].
    change Byte.max_unsigned with 255 in *.
    pose proof (proj1 (job_merge_word b0 b1 b2 b3 v H0 H1 H2 H3 Hrange) Hmerge).
    entailer!.
  - assert (Hv : 0 <= v < 4294967296) by lia.
    assert (Hmerge : merge_n_bytes [b0; b1; b2; b3]%vector v).
    { apply job_merge_word; lia. }
    change (valid_unsigned_value 4 v) with (0 <= v < 4294967296).
    entailer!.
Qed.

Local Lemma job_bytes_append p left right :
  UCharArray.full p 4 left ** UCharArray.full (p + 4) 4 right |--
  UCharArray.full p 8 (left ++ right).
Proof.
  replace (p + 4) with (p + 4 * sizeof(UCHAR)) by (simpl_nonptr_sizeof; lia).
  apply (UCharArray.full_merge_to_full p 4 8); lia.
Qed.

Local Lemma job_bytes_split p bytes :
  UCharArray.full p 8 bytes |--
  UCharArray.full p 4 (sublist 0 4 bytes) **
  UCharArray.full (p + 4) 4 (sublist 4 8 bytes).
Proof.
  replace (p + 4) with (p + 4 * sizeof(UCHAR)) by (simpl_nonptr_sizeof; lia).
  apply (UCharArray.full_split_to_full p 4 8); lia.
Qed.

Lemma job_storage p job :
  job_layout ->
  StructPredJob p job --||--
  “ aligned_4 p ” && qsort_element_at (qsort_pure_repr job_repr) p 8 job.
Proof.
  intro Hlayout.
  destruct (Hlayout p) as [Hpriority Hid].
  unfold StructPredJob, qsort_element_at.
  rewrite Hpriority, Hid, !job_uint_four.
  split.
  - Intros b0 b1 b2 b3 b4 b5 b6 b7.
    Exists ([b0; b1; b2; b3; b4; b5; b6; b7]%list).
    rewrite logic_equiv_sepcon_comm at 1.
    sep_apply (job_bytes_append p [b0; b1; b2; b3] [b4; b5; b6; b7]).
    unfold qsort_pure_repr, job_repr.
    entailer_with ltac:(idtac).
    + exact (proj1 (proj2 H)).
    + exact (proj1 (proj2 H0)).
    + intros i Hi.
      assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) as Hindex by lia.
      repeat destruct Hindex as [Hindex | Hindex]; subst i; unfold Znth; simpl; lia.
    + exact (proj1 H).
  - Intros bytes.
    prop_apply (UCharArray.full_length p 8 bytes). Intros.
    match goal with Hlen : Z.of_nat (List.length bytes) = 8 |- _ =>
      destruct bytes as [|b0 [|b1 [|b2 [|b3 [|b4 [|b5 [|b6 [|b7 [|extra rest]]]]]]]]];
      simpl in Hlen; try lia
    end.
    sep_apply job_bytes_split.
    unfold qsort_pure_repr, job_repr.
    Intros.
    match goal with Hrepr : Job_priority job = _ /\ _ /\ _ |- _ =>
      destruct Hrepr as [Hleft [Hright Hbytes]]
    end.
    assert (0 <= b0 <= 255) by exact (Hbytes 0 ltac:(lia)).
    assert (0 <= b1 <= 255) by exact (Hbytes 1 ltac:(lia)).
    assert (0 <= b2 <= 255) by exact (Hbytes 2 ltac:(lia)).
    assert (0 <= b3 <= 255) by exact (Hbytes 3 ltac:(lia)).
    assert (0 <= b4 <= 255) by exact (Hbytes 4 ltac:(lia)).
    assert (0 <= b5 <= 255) by exact (Hbytes 5 ltac:(lia)).
    assert (0 <= b6 <= 255) by exact (Hbytes 6 ltac:(lia)).
    assert (0 <= b7 <= 255) by exact (Hbytes 7 ltac:(lia)).
    Exists b0 b1 b2 b3 b4 b5 b6 b7.
    entailer_with ltac:(lia).
    + change (UCharArray.full p 4 [b0; b1; b2; b3] **
          UCharArray.full (p + 4) 4 [b4; b5; b6; b7] |--
        UCharArray.full (p + 4) 4 [b4; b5; b6; b7] **
          UCharArray.full p 4 [b0; b1; b2; b3]).
      cancel.
    + unfold aligned_4, aligned, Arch.aligned in *.
      rewrite Z.add_mod, H by lia. reflexivity.
Qed.

Definition job_array_aligned (p count : Z) : Prop :=
  count <> 0 -> aligned_4 p.

Lemma job_slot_aligned base count p :
  job_array_aligned base count ->
  qsort_slot_address base count 8 p ->
  aligned_4 p.
Proof.
  intros Halign [i [Hi ->]].
  specialize (Halign ltac:(lia)).
  unfold aligned_4 in *.
  rewrite Z.add_mod, Halign, Z.mul_mod by lia.
  change (8 mod 4) with 0. now rewrite Z.mul_0_r.
Qed.

Local Lemma job_array_cells p values :
  job_layout ->
  job_array_aligned p (Zlength values) ->
  forall i,
  store_array_rec StoreStructJobAsElement.storeA p (Z.of_nat i)
    (Z.of_nat i + Zlength values) values --||--
  store_array_rec (fun p k => qsort_element_at (qsort_pure_repr job_repr) (p + k * 8) 8)
    p (Z.of_nat i) (Z.of_nat i + Zlength values) values.
Proof.
  intro Hlayout.
  induction values as [|job rest IH]; intros Halign i.
  - reflexivity.
  - cbn [store_array_rec].
    replace (Z.of_nat i + Zlength (job :: rest)) with
      (Z.of_nat (S i) + Zlength rest) by (rewrite Zlength_cons; lia).
    replace (Z.of_nat i + 1) with (Z.of_nat (S i)) by lia.
    assert (Hnonempty : Zlength (job :: rest) <> 0).
    { rewrite Zlength_cons. pose proof (Zlength_nonneg rest). lia. }
    assert (Hslot : aligned_4 (p + Z.of_nat i * 8)).
    { eapply job_slot_aligned with (base := p) (count := 1 + Z.of_nat i).
      - intros _. apply Halign, Hnonempty.
      - exists (Z.of_nat i). lia. }
    rewrite IH by (intros _; apply Halign, Hnonempty).
    unfold StoreStructJobAsElement.storeA.
    change StoreStructJobAsElement.sizeA with 8.
    rewrite (job_storage _ _ Hlayout).
    split; apply derivable1_sepcon_mono; try reflexivity; entailer!.
Qed.

Local Lemma job_array_base_aligned p values :
  job_layout ->
  StructJobArray.full p (Zlength values) values |--
  “ job_array_aligned p (Zlength values) ”.
Proof.
  intro Hlayout.
  unfold StructJobArray.full, store_array, job_array_aligned.
  destruct values as [|job rest].
  - rewrite Zlength_nil. entailer!.
  - cbn [store_array_rec StoreStructJobAsElement.storeA].
    rewrite Z.mul_0_l, Z.add_0_r.
    rewrite (job_storage p job Hlayout). entailer!.
Qed.

Lemma job_array_to_bytes p count values :
  job_layout ->
  StructJobArray.full p count values |--
  EX rows : list (list Z),
    “ job_array_aligned p count ” &&
    “ Forall2 job_repr rows values ” && UCharArray2.full p count 8 rows.
Proof.
  intro Hlayout.
  prop_apply (StructJobArray.full_Zlength p count values). Intros.
  subst count.
  prop_apply (job_array_base_aligned p values Hlayout). Intros.
  transitivity (EX rows : list (list Z),
    UCharArray2.full p (Zlength values) 8 rows **
    qsort_reprs (qsort_pure_repr job_repr) values rows).
  - rewrite qsort_reprs_array. unfold StructJobArray.full, store_array.
    apply (proj1 (job_array_cells p values Hlayout ltac:(assumption) 0)).
  - Intros rows. Exists rows. rewrite qsort_reprs_pure. entailer!.
Qed.

Lemma job_array_from_bytes p count values :
  count = Zlength values ->
  job_layout ->
  job_array_aligned p count ->
  (EX rows : list (list Z),
    “ Forall2 job_repr rows values ” && UCharArray2.full p count 8 rows) |--
  StructJobArray.full p count values.
Proof.
  intros -> Hlayout Halign.
  transitivity (EX rows : list (list Z),
    UCharArray2.full p (Zlength values) 8 rows **
    qsort_reprs (qsort_pure_repr job_repr) values rows).
  - Intros rows. Exists rows. rewrite qsort_reprs_pure. entailer!.
  - rewrite qsort_reprs_array. unfold StructJobArray.full, store_array.
    apply (proj2 (job_array_cells p values Hlayout Halign 0)).
Qed.
