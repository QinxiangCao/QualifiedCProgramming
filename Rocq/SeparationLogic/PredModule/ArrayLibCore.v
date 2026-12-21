(** Derived array predicates; public entry point: [FullPredDef]. *)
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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Import ListNotations.
Local Open Scope list.

Module Type ArrayLibCoreSig
  (ArchImpl : CArchSig)
  (Endian : CEndianSig)
  (CRules: SeparationLogicSig)
  (DePredSig : DerivedPredSig ArchImpl Endian CRules)
  (SLibSig : StoreLibSig ArchImpl Endian CRules DePredSig).

Import CRules.
Import DePredSig.
Import SLibSig.
Local Open Scope sac_scope.  

Module Type ELEMENT_CELL.
  Parameter Inline A : Type.
  Parameter Inline sizeA : Z.
  Parameter Inline cell : addr -> A -> Assertion.
  Parameter Inline undef_cell : addr -> Assertion.
  Axiom cell_to_undef : forall p a, cell p a |-- undef_cell p.
  Axiom cell_to_align : forall p a, cell p a |-- store_align_n sizeA.
  Axiom undef_cell_to_align : forall p, undef_cell p |-- store_align_n sizeA.
End ELEMENT_CELL.

Section GeneralArrayLib.
  Variable (A : Type).
  Variable (P : Z -> A -> Assertion).

  Lemma store_array_rec_length: forall lo hi (l : list A),
  indexed_seg P lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof.
    intros.
    revert lo; induction l; simpl indexed_seg; intros.
    + entailer!. simpl in *; lia.
    + prop_apply IHl.
      entailer!. simpl in * ; lia.
  Qed.

  Lemma store_array_rec_Zlength: forall lo hi (l : list A),
    indexed_seg P lo hi l |-- “ Zlength l = hi - lo ”.
  Proof.
    intros.
    prop_apply store_array_rec_length.
    Intros.
    rewrite Zlength_correct.
    entailer!.
  Qed.

  Lemma store_array_rec_nil : forall lo (l : list A),
    indexed_seg P lo lo l |-- “ l = nil ” && emp.
  Proof.
    intros.
    prop_apply (store_array_rec_length lo lo l).
    Intros.
    destruct l ; simpl in * ; try entailer!.
  Qed.

  Lemma store_array_rec_valid: forall lo hi (l : list A),
    indexed_seg P lo hi l |-- “ lo <= hi ”.
  Proof.
    intros.
    prop_apply store_array_rec_length.
    entailer!.
  Qed.

  Lemma store_array_length: forall n (l : list A),
    indexed_full P n l |-- “ Z.of_nat (length l) = n ”.
  Proof.
    intros.
    unfold indexed_full.
    prop_apply store_array_rec_length.
    entailer!. 
  Qed.

  Lemma store_array_Zlength: forall n (l : list A),
    indexed_full P n l |-- “ Zlength l = n ”.
  Proof.
    intros. rewrite Zlength_correct.
    apply store_array_length.
  Qed.

  Lemma store_array_valid: forall n (l : list A),
    indexed_full P n l |-- “ 0 <= n ”.
  Proof.
    intros.
    prop_apply store_array_length.
    entailer!.
  Qed.

  Lemma store_array_missing_i_rec_length: forall i lo hi (l : list A),
    indexed_missing_i P i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
  Proof.
    intros.
    revert i lo hi; induction l; simpl; intros.
    + entailer!.
    + Split; Intros.
      - prop_apply store_array_rec_length.
        Intros. simpl length.
        entailer!.
      - prop_apply IHl. simpl length.
        entailer!.
  Qed.

  Lemma store_array_missing_i_rec_Zlength: forall i lo hi (l : list A),
    indexed_missing_i P i lo hi l |-- “ Zlength l = hi - lo ”.
  Proof.
    intros.
    prop_apply store_array_missing_i_rec_length.
    Intros.
    rewrite Zlength_correct.
    entailer!.
  Qed.

  Lemma store_array_missing_i_rec_valid: forall i lo hi (l : list A),
    indexed_missing_i P i lo hi l |-- “ lo <= hi ”.
  Proof.
    intros.
    prop_apply store_array_missing_i_rec_length.
    entailer!.
  Qed.

  Lemma store_array_missing_i_valid: forall i n (l : list A),
    indexed_missing_i P i 0 n l |-- “ 0 <= n ”.
  Proof.
    intros.
    prop_apply store_array_missing_i_rec_length.
    entailer!.
  Qed.

  Lemma store_array_rec_split_to_missing_i : forall lo n m (l : list A) a,
    lo <= n < m ->
    indexed_seg P lo m l |--
      P n (Znth (n - lo) l a) ** indexed_missing_i P n lo m l.
  Proof.
    intros.
    revert H.
    rename m into hi.
    revert lo; induction l; intros; simpl; intros.
    + entailer!.
    + pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
      - Right.
        sep_apply IHl; [ | lia ].
        rewrite Znth_cons by lia.
        replace (n - (lo + 1)) with (n - lo - 1) by lia.
        entailer!.
      - rewrite <- derivable1_orp_intros1.
        subst n.
        replace (lo - lo) with 0 by lia.
        entailer!.
  Qed. 

  Lemma store_array_split_to_missing_i : forall n m (l : list A) a,
    0 <= n < m ->
    indexed_full P m l |-- P n (Znth n l a) ** indexed_missing_i P n 0 m l.
  Proof.
    intros.
    revert H.
    unfold indexed_full.
    replace n with (n - 0) at 4 by lia.
    eapply store_array_rec_split_to_missing_i.
  Qed. 

  Lemma store_array_missing_i_merge_to_rec: forall lo n m a (l: list A),
    lo <= n < m -> 
    P n a ** indexed_missing_i P n lo m l |--
      indexed_seg P lo m (replace_Znth (n - lo) a l).
  Proof.
    intros.
    revert H.
    revert lo; induction l; intros; simpl.
    + entailer!.
    + Split; Intros.
      - subst n.
        replace (lo - lo) with 0 by lia.
        simpl.
        entailer!.
      - sep_apply IHl; [ | lia ].
        entailer!.
        rewrite replace_Znth_cons by lia.
        replace (n - (lo + 1)) with (n - lo - 1) by lia.
        simpl.
        entailer!.
  Qed.

  Lemma store_array_missing_i_merge_to_array: forall n m a (l: list A),
    0 <= n < m -> 
    P n a ** indexed_missing_i P n 0 m l |--
      indexed_full P m (replace_Znth n a l).
  Proof.
    intros.
    unfold indexed_full.
    replace n with (n - 0) at 3 by lia.
    eapply store_array_missing_i_merge_to_rec;auto.
  Qed.

  (** Address-independent indexed folding exposes the same merge operation as
      its one-dimensional array instances.  The leaf predicate remains [P]. *)
  Lemma indexed_missing_i_merge_to_full: forall i n a (l : list A),
    0 <= i < n ->
    P i a ** indexed_missing_i P i 0 n l |--
      indexed_full P n (replace_Znth i a l).
  Proof. exact store_array_missing_i_merge_to_array. Qed.

End GeneralArrayLib.

Section MissingArrayLib.
  Variable (A : Type).
  Variable (P : Z -> A -> Assertion).

  Definition missing_cell (holes : list Z) (i : Z) (a : A) : Assertion :=
    “ In i holes ” && emp || “ ~ In i holes ” && P i a.

  (* Holes designate absolute indices. They leave the underlying list intact. *)
  Definition indexed_missing (holes : list Z) (lo hi : Z)
      (l : list A) : Assertion :=
    indexed_seg (missing_cell holes) lo hi l.

  Local Lemma indexed_missing_cons holes lo hi a l :
    indexed_missing holes lo hi (a :: l) --||--
    missing_cell holes lo a ** indexed_missing holes (lo + 1) hi l.
  Proof. reflexivity. Qed.

  Local Lemma missing_cell_hole holes i a :
    In i holes -> missing_cell holes i a --||-- emp.
  Proof.
    intro Hin. split; unfold missing_cell.
    - Split; Intros; [cancel | contradiction].
    - Left. split_pure_spatial; [cancel | dump_pre_spatial; exact Hin].
  Qed.

  Local Lemma missing_cell_present holes i a :
    ~ In i holes -> missing_cell holes i a --||-- P i a.
  Proof.
    intro Hout. split; unfold missing_cell.
    - Split; Intros; [contradiction | cancel].
    - Right. split_pure_spatial; [cancel | dump_pre_spatial; exact Hout].
  Qed.

  Local Lemma missing_cell_congr holes holes' i a :
    (In i holes <-> In i holes') ->
    missing_cell holes i a --||-- missing_cell holes' i a.
  Proof.
    intro Hiff. split; unfold missing_cell; Split; Intros.
    - Left. split_pure_spatial; [cancel | dump_pre_spatial; tauto].
    - Right. split_pure_spatial; [cancel | dump_pre_spatial; tauto].
    - Left. split_pure_spatial; [cancel | dump_pre_spatial; tauto].
    - Right. split_pure_spatial; [cancel | dump_pre_spatial; tauto].
  Qed.

  Lemma indexed_missing_empty lo hi l :
    indexed_missing [] lo hi l --||-- indexed_seg P lo hi l.
  Proof.
    revert lo. induction l; intro lo.
    - reflexivity.
    - cbn [indexed_seg].
      rewrite indexed_missing_cons, missing_cell_present by (simpl; tauto).
      now rewrite IHl.
  Qed.

  Lemma indexed_missing_Zlength holes lo hi l :
    indexed_missing holes lo hi l |-- “ Zlength l = hi - lo ”.
  Proof. apply (store_array_rec_Zlength A (missing_cell holes)). Qed.

  Local Lemma indexed_missing_ignore_past holes i lo hi l :
    i < lo ->
    indexed_missing (i :: holes) lo hi l --||--
    indexed_missing holes lo hi l.
  Proof.
    revert lo. induction l; intros lo Hi; [reflexivity|].
    rewrite !indexed_missing_cons.
    rewrite (missing_cell_congr (i :: holes) holes) by (simpl; intuition lia).
    now rewrite IHl by lia.
  Qed.

  Local Lemma indexed_missing_replace holes lo hi i a l :
    lo <= i < hi -> ~ In i holes ->
    indexed_missing holes lo hi (replace_Znth (i - lo) a l) --||--
    P i a ** indexed_missing (i :: holes) lo hi l.
  Proof.
    revert lo.
    induction l as [|b l IH]; intros lo Hi Hfresh.
    - unfold indexed_missing. simpl. split; Intros; lia.
    - destruct (Z.eq_dec lo i) as [-> | Hd].
      + rewrite Z.sub_diag.
        cbn [replace_Znth Z.to_nat replace_nth].
        rewrite !indexed_missing_cons.
        rewrite (missing_cell_present holes) by exact Hfresh.
        rewrite (missing_cell_hole (i :: holes)) by (left; reflexivity).
        rewrite indexed_missing_ignore_past by lia.
        elim_emp. reflexivity.
      + rewrite replace_Znth_cons by lia.
        rewrite !indexed_missing_cons.
        rewrite (missing_cell_congr (i :: holes) holes)
          by (simpl; intuition congruence).
        replace (i - lo - 1) with (i - (lo + 1)) by lia.
        rewrite IH by (assumption || lia).
        apply logic_equiv_sepcon_swap.
  Qed.

  Lemma indexed_missing_split holes lo hi i l default :
    lo <= i < hi -> ~ In i holes ->
    indexed_missing holes lo hi l |--
    P i (Znth (i - lo) l default) **
    indexed_missing (i :: holes) lo hi l.
  Proof.
    intros Hi Hfresh.
    pose proof (indexed_missing_replace holes lo hi i
      (Znth (i - lo) l default) l Hi Hfresh) as H.
    rewrite replace_Znth_Znth in H. exact (proj1 H).
  Qed.

  Lemma indexed_missing_merge holes lo hi i a l :
    lo <= i < hi -> ~ In i holes ->
    P i a ** indexed_missing (i :: holes) lo hi l |--
    indexed_missing holes lo hi (replace_Znth (i - lo) a l).
  Proof.
    intros Hi Hfresh. exact (proj2 (indexed_missing_replace holes lo hi i a l Hi Hfresh)).
  Qed.

  Lemma indexed_missing_singleton lo hi i l :
    lo <= i < hi ->
    indexed_missing [i] lo hi l --||--
    indexed_missing_i P i lo hi l.
  Proof.
    revert lo. induction l as [|a l IH]; intros lo Hi.
    - unfold indexed_missing. simpl. split.
      + Intros. lia.
      + intros m Hfalse. contradiction.
    - rewrite indexed_missing_cons. cbn [indexed_missing_i].
      destruct (Z.eq_dec lo i) as [-> | Hd].
      + rewrite missing_cell_hole by (left; reflexivity).
        rewrite indexed_missing_ignore_past by lia.
        rewrite indexed_missing_empty. elim_emp.
        split.
        * Left. split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
        * Split; Intros; [reflexivity | lia].
      + rewrite missing_cell_present by (simpl; intuition congruence).
        rewrite IH by lia.
        split.
        * Right. split_pure_spatial; [cancel | dump_pre_spatial; lia].
        * Split; Intros; [lia | reflexivity].
  Qed.

End MissingArrayLib.

Section IndexedOperations.
Context {A : Type} (P : Z -> A -> Assertion).

Lemma indexed_seg_empty lo hi :
  indexed_seg P lo hi nil = “ lo = hi ” && emp.
Proof. reflexivity. Qed.

Lemma indexed_seg_unfold lo hi a l :
  indexed_seg P lo hi (a :: l) = P lo a ** indexed_seg P (lo + 1) hi l.
Proof. reflexivity. Qed.

Lemma indexed_seg_empty_intro lo : emp |-- indexed_seg P lo lo nil.
Proof.
  rewrite indexed_seg_empty.
  split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
Qed.

Lemma indexed_seg_decompose prefix a suffix lo hi :
  indexed_seg P lo hi (prefix ++ a :: suffix) |--
  indexed_seg P lo (lo + Zlength prefix) prefix **
  P (lo + Zlength prefix) a **
  indexed_seg P (lo + Zlength prefix + 1) hi suffix.
Proof.
  revert lo. induction prefix as [|v prefix IH]; intros lo.
  - cbn [app]. rewrite Zlength_nil, Z.add_0_r, indexed_seg_unfold.
    rewrite indexed_seg_empty.
    split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  - cbn [app]. rewrite Zlength_cons, !indexed_seg_unfold.
    replace (lo + Z.succ (Zlength prefix)) with (lo + 1 + Zlength prefix) by lia.
    sep_apply (IH (lo + 1)). cancel.
Qed.

Lemma indexed_seg_merge lo mid hi left right :
  indexed_seg P lo mid left ** indexed_seg P mid hi right |--
  indexed_seg P lo hi (left ++ right).
Proof.
  revert lo. induction left; intros; cbn [app indexed_seg].
  - Intros. subst. cancel.
  - sep_apply (IHleft (lo + 1)). cancel.
Qed.

Lemma indexed_seg_append lo hi l a :
  indexed_seg P lo hi l ** P hi a |--
  indexed_seg P lo (hi + 1) (l ++ [a]).
Proof.
  revert lo. induction l; intros; cbn [app indexed_seg].
  - Intros. subst. split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
  - sep_apply (IHl (lo + 1)). cancel.
Qed.

Lemma indexed_seg_compose prefix a suffix lo hi :
  indexed_seg P lo (lo + Zlength prefix) prefix **
  P (lo + Zlength prefix) a **
  indexed_seg P (lo + Zlength prefix + 1) hi suffix |--
  indexed_seg P lo hi (prefix ++ a :: suffix).
Proof.
  sep_apply (indexed_seg_append lo (lo + Zlength prefix) prefix a).
  replace (prefix ++ a :: suffix) with ((prefix ++ a :: nil) ++ suffix)
    by (rewrite <- app_assoc; reflexivity).
  apply indexed_seg_merge.
Qed.

Lemma indexed_seg_split lo mid hi (values : list A) :
  lo <= mid <= hi ->
  indexed_seg P lo hi values |--
    indexed_seg P lo mid (sublist 0 (mid - lo) values) **
    indexed_seg P mid hi (sublist (mid - lo) (hi - lo) values).
Proof.
  revert lo mid hi.
  induction values as [|a values IH]; intros lo mid hi Hbounds.
  - rewrite !Zsublist_of_nil. cbn [indexed_seg].
    Intros. subst. split_pure_spatial; [cancel | split_pures; dump_pre_spatial; lia].
  - prop_apply (store_array_rec_Zlength A P lo hi (a :: values)).
    Intros_p Hlen.
    destruct (Z_lt_ge_dec mid (lo + 1)).
    + assert (mid = lo) by lia; subst mid.
      replace (lo - lo) with 0 by lia.
      rewrite Zsublist_nil by lia.
      rewrite sublist_self by lia.
      cbn [indexed_seg].
      split_pure_spatial; [cancel | dump_pre_spatial; reflexivity].
    + rewrite sublist_cons1 by lia.
      rewrite sublist_cons2; try lia.
      replace (mid - lo - 1) with (mid - (lo + 1)) by lia.
      replace (hi - lo - 1) with (hi - (lo + 1)) by lia.
      cbn [indexed_seg].
      sep_apply (IH (lo + 1) mid hi ltac:(lia)).
      cancel.
Qed.

Lemma indexed_seg_reindex (Q : Z -> A -> Assertion) shift lo hi l :
  (forall i a, P i a = Q (i - shift) a) ->
  indexed_seg P lo hi l |-- indexed_seg Q (lo - shift) (hi - shift) l.
Proof.
  intros Hcell. revert lo. induction l; intros; cbn [indexed_seg].
  - Intros. split_pure_spatial; [cancel | dump_pre_spatial; lia].
  - rewrite Hcell. sep_apply (IHl (lo + 1)).
    replace (lo + 1 - shift) with (lo - shift + 1) by lia.
    cancel.
Qed.
End IndexedOperations.

Section IndexedUndefOperations.
Context (P : Z -> Assertion).

Lemma indexed_undef_seg_empty lo hi :
  indexed_undef_seg P lo hi O = “ lo = hi ” && emp.
Proof. reflexivity. Qed.

Lemma indexed_undef_seg_unfold lo hi n :
  indexed_undef_seg P lo hi (S n) = P lo ** indexed_undef_seg P (lo + 1) hi n.
Proof. reflexivity. Qed.

Lemma indexed_undef_full_unfold n :
  0 < n -> indexed_undef_full P n --||--
    P 0 ** indexed_undef_seg P 1 n (Z.to_nat (n - 1)).
Proof.
  intros Hn. unfold indexed_undef_full.
  replace (Z.to_nat n) with (S (Z.to_nat (n - 1))) by lia.
  reflexivity.
Qed.

Lemma indexed_undef_seg_reindex (Q : Z -> Assertion) shift lo hi n :
  (forall i, P i = Q (i - shift)) ->
  indexed_undef_seg P lo hi n |-- indexed_undef_seg Q (lo - shift) (hi - shift) n.
Proof.
  intros Hcell. revert lo. induction n; intros; cbn [indexed_undef_seg].
  - Intros. split_pure_spatial; [cancel | dump_pre_spatial; lia].
  - rewrite Hcell. sep_apply (IHn (lo + 1)).
    replace (lo + 1 - shift) with (lo - shift + 1) by lia. cancel.
Qed.
End IndexedUndefOperations.

Module ArrayLib (EC: ELEMENT_CELL).

Import EC.

Definition index_addr (base i : Z) : addr :=
  base + i * sizeA.

Definition at_ (base i : Z) (a : A) : Assertion :=
  cell (index_addr base i) a.

Definition undef_at (base i : Z) : Assertion :=
  undef_cell (index_addr base i).

Definition mixed_at (x : addr) (lo : Z) (a : option A) :=
  match a with 
    | Some v => at_ x lo v
    | None => undef_at x lo
  end.

Definition seg x lo hi (l : list A): Assertion :=
  indexed_seg (at_ x) lo hi l.

Definition missing_i x i lo hi (l : list A): Assertion :=
  indexed_missing_i (at_ x) i lo hi l.

Definition missing x holes lo hi (l : list A) : Assertion :=
  indexed_missing A (at_ x) holes lo hi l.

Lemma missing_empty x lo hi l : missing x [] lo hi l --||-- seg x lo hi l.
Proof. apply indexed_missing_empty. Qed.

Lemma missing_singleton x i lo hi l :
  lo <= i < hi -> missing x [i] lo hi l --||-- missing_i x i lo hi l.
Proof. apply indexed_missing_singleton. Qed.

Lemma missing_split x holes lo hi i l default :
  lo <= i < hi -> ~ In i holes ->
  missing x holes lo hi l |--
  cell (x + i * sizeA) (Znth (i - lo) l default) **
  missing x (i :: holes) lo hi l.
Proof. apply (indexed_missing_split A (at_ x)). Qed.

Lemma missing_merge x holes lo hi i a l :
  lo <= i < hi -> ~ In i holes ->
  cell (x + i * sizeA) a ** missing x (i :: holes) lo hi l |--
  missing x holes lo hi (replace_Znth (i - lo) a l).
Proof. apply (indexed_missing_merge A (at_ x)). Qed.

Definition full x n (l : list A): Assertion :=
  indexed_full (at_ x) n l.

Definition undef_seg x lo hi : Assertion :=
  indexed_undef_seg (undef_at x) lo hi (Z.to_nat (hi - lo)).

Definition undef_missing_i x i lo hi : Assertion :=
  indexed_undef_missing_i (undef_at x) i lo hi (Z.to_nat (hi - lo)).

Definition undef_full x n : Assertion :=
  indexed_undef_full (undef_at x) n.

Definition seg_shape x lo hi : Assertion :=
  indexed_undef_seg (fun i => EX a, at_ x i a) lo hi (Z.to_nat (hi - lo)).

Definition missing_i_shape x i lo hi : Assertion :=
  indexed_undef_missing_i
    (fun j => EX a, at_ x j a) i lo hi (Z.to_nat (hi - lo)).

Definition full_shape x n : Assertion :=
  indexed_undef_full (fun i => EX a, at_ x i a) n.

Definition mixed_seg x lo hi (l : list (option A)) : Assertion :=
  indexed_seg (mixed_at x) lo hi l.

Definition mixed_missing_i x i lo hi (l : list (option A)) : Assertion :=
  indexed_missing_i (mixed_at x) i lo hi l.

Definition mixed_full x n (l : list (option A)) : Assertion :=
  indexed_full (mixed_at x) n l.

Lemma at_addr : forall base i a,
  at_ base i a --||-- cell (base + i * sizeA) a.
Proof. intros. reflexivity. Qed.

Lemma undef_at_addr : forall base i,
  undef_at base i --||-- undef_cell (base + i * sizeA).
Proof. intros. reflexivity. Qed.

Lemma at_zero : forall base a,
  at_ base 0 a --||-- cell base a.
Proof.
  intros.
  unfold at_, index_addr.
  replace (base + 0 * sizeA) with base by ring.
  reflexivity.
Qed.

Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- undef_cell base.
Proof.
  intros.
  unfold undef_at, index_addr.
  replace (base + 0 * sizeA) with base by ring.
  reflexivity.
Qed.

Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- undef_cell (x + lo * sizeA).
Proof.
  intros.
  destruct a; simpl.
  + apply cell_to_undef.
  + entailer!.
Qed.

Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
Proof.
  intros.
  unfold at_, index_addr.
  replace (base + n * sizeA + i * sizeA)
    with (base + (n + i) * sizeA) by ring.
  reflexivity.
Qed.

Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
Proof.
  intros.
  unfold undef_at, index_addr.
  replace (base + n * sizeA + i * sizeA)
    with (base + (n + i) * sizeA) by ring.
  reflexivity.
Qed.

Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
Proof.
  intros.
  destruct a; simpl.
  + replace (lo + n) with (n + lo) by lia.
    apply at_shift.
  + replace (lo + n) with (n + lo) by lia.
    apply undef_at_shift.
Qed.

(** length Lemmas *)

Lemma seg_length: forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  revert lo; induction l; unfold seg ; simpl ; intros.
  + entailer!.
  + prop_apply IHl.
    entailer!. 
Qed.

Lemma seg_Zlength: forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  prop_apply seg_length.
  Intros.
  rewrite Zlength_correct.
  entailer!.
Qed.

Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
Proof.
  intros.
  prop_apply seg_length.
  Intros.
  destruct l ; simpl in * ; try entailer!.
Qed.

Lemma seg_single : forall x lo a, 
  cell (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
Proof.
  intros.
  unfold seg.
  simpl.
  entailer!.
Qed.

Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  entailer!.
Qed.

Lemma undef_seg_single: forall x lo,
  undef_cell (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (lo + 1 - lo)) with 1%nat by lia.
  simpl.
  entailer!.
Qed.

Lemma seg_shape_single : forall x lo a,
  cell (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (lo + 1 - lo)) with 1%nat by lia.
  simpl.
  Exists a.
  entailer!.
Qed.

Lemma full_length: forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
Proof.
  intros.
  unfold full.
  prop_apply seg_length.
  entailer!. 
Qed.

Lemma full_Zlength: forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
Proof.
  intros. rewrite Zlength_correct.
  apply full_length.
Qed.

Lemma mixed_seg_length: forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_length.
Qed.

Lemma mixed_seg_Zlength: forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_Zlength.
Qed.

Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_nil.
Qed.

Lemma mixed_full_length: forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
Proof.
  intros.
  unfold mixed_full.
  apply store_array_length.
Qed.

Lemma mixed_full_Zlength: forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
Proof.
  intros. rewrite Zlength_correct.
  apply mixed_full_length.
Qed.

Lemma mixed_missing_i_length: forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold mixed_missing_i.
  apply store_array_missing_i_rec_length.
Qed.

Lemma mixed_missing_i_Zlength: forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold mixed_missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

Lemma missing_i_length: forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold missing_i.
  apply store_array_missing_i_rec_length.
Qed.

Lemma missing_i_Zlength: forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

(* Basic Properties *)

Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
Proof.
  intros.
  unfold seg.
  prop_apply store_array_rec_length.
  entailer!.
Qed.

Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
Proof.
  intros.
  prop_apply mixed_seg_length.
  entailer!.
Qed.

Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
Proof.
  intros.
  unfold undef_seg.
  destruct (Z_le_gt_dec lo hi) as [H | H].
  - entailer!.
  - replace (Z.to_nat (hi - lo)) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
Proof.
  intros.
  unfold seg_shape.
  destruct (Z_le_gt_dec lo hi) as [H | H].
  - entailer!.
  - replace (Z.to_nat (hi - lo)) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
Proof.
  intros.
  unfold seg.
  simpl.
  split ; entailer!.
Qed.

Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  split; entailer!.
Qed.

Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- cell (x + lo * sizeA) a ** seg x (lo + 1) hi l.
Proof.
  intros.
  unfold seg.
  simpl.
  entailer!.
Qed.

Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||--
  (match a with Some v => cell (x + lo * sizeA) v
              | None => undef_cell (x + lo * sizeA) end) **
  mixed_seg x (lo + 1) hi l.
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  entailer!.
Qed.

Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- undef_cell (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  entailer!.
Qed.

Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, cell (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  split ; 
  entailer!.
Qed.

Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
Proof.
  intros.
  unfold missing_i.
  simpl.
  entailer!.
Qed.

Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
Proof.
  intros.
  unfold mixed_missing_i.
  simpl.
  entailer!.
Qed.

Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
Proof.
  intros.
  unfold undef_missing_i.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
Proof.
  intros.
  unfold missing_i_shape, seg_shape, at_, index_addr.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l || 
   “ i > lo ” && cell (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
Proof.
  intros.
  unfold missing_i.
  simpl.
  entailer!.
Qed.

Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
Proof.
  intros.
  unfold mixed_missing_i.
  simpl.
  entailer!.
Qed.

Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi || 
   “ i > lo ” && undef_cell (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
Proof.
  intros.
  unfold undef_missing_i.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi || 
   “ i > lo ” && (EX a, cell (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
Proof.
  intros.
  unfold missing_i_shape, seg_shape, at_, index_addr.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
Proof.
  intros.
  unfold full, indexed_full.
  simpl.
  split; entailer!.
Qed.

Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
Proof.
  intros.
  unfold mixed_full, indexed_full.
  simpl.
  split; entailer!.
Qed.

Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
Proof.
  intros.
  unfold undef_full, indexed_undef_full.
  simpl.
  split; entailer!.
Qed.

Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
Proof.
  intros.
  unfold full_shape, indexed_undef_full.
  simpl.
  split; entailer!.
Qed.

Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- cell x a ** seg x 1 n l.
Proof.
  intros.
  unfold full, indexed_full.
  simpl.
  rewrite at_zero.
  entailer!.
Qed.

Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
Proof.
  intros.
  unfold mixed_full, mixed_seg, indexed_full.
  simpl.
  entailer!.
Qed.

Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 -> 
  undef_full x (n + 1) --||-- undef_cell x ** undef_seg x 1 (n + 1).
Proof.
  intros.
  unfold undef_full, indexed_undef_full, undef_seg.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  simpl.
  rewrite undef_at_zero.
  replace (Z.to_nat (n + 1 - 1)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 -> 
  full_shape x (n + 1) --||-- EX a, cell x a ** seg_shape x 1 (n + 1).
Proof.
  intros.
  unfold full_shape, seg_shape, indexed_undef_full.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  simpl.
  unfold at_, index_addr.
  simpl. rewrite Z.add_0_r.
  replace (Z.to_nat (n + 1 - 1)) with (Z.to_nat n) by lia.
  split ; entailer!.
Qed.

Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).

(* Transition Lemmas *)

(* Transition lemma families, grouped by source prefix.
   mixed_at_to_*:
     mixed_at_to_undef_at

   seg_to_*:
     seg_to_mixed_seg
     seg_to_full
     seg_to_undef_seg
     seg_to_seg_shape

   mixed_seg_to_*:
     mixed_seg_to_seg
     mixed_seg_to_mixed_full
     mixed_seg_to_undef_seg
     mixed_seg_to_undef_full

   full_to_*:
     full_to_seg
     full_to_mixed_seg
     full_to_mixed_full
     full_to_undef_full
     full_to_full_shape

   mixed_full_to_*:
     mixed_full_to_mixed_seg
     mixed_full_to_full
     mixed_full_to_undef_seg
     mixed_full_to_undef_full

   undef_seg_to_*:
     undef_seg_to_mixed_seg
     undef_seg_to_undef_full

   undef_full_to_*:
     undef_full_to_undef_seg
     undef_full_to_mixed_seg
     undef_full_to_mixed_full

   seg_shape_to_*:
     seg_shape_to_full_shape
     seg_shape_to_undef_seg

   full_shape_to_*:
     full_shape_to_seg_shape
     full_shape_to_undef_full

   missing_i_to_*:
     missing_i_to_seg_head
     missing_i_to_seg_tail
     missing_i_to_mixed_missing_i
     missing_i_to_undef_missing_i
     missing_i_to_missing_i_shape

   mixed_missing_i_to_*:
     mixed_missing_i_to_mixed_seg_head
     mixed_missing_i_to_mixed_seg_tail
     mixed_missing_i_to_missing_i
     mixed_missing_i_to_undef_missing_i

   undef_missing_i_to_*:
     undef_missing_i_to_undef_seg_head
     undef_missing_i_to_undef_seg_tail
     undef_missing_i_to_mixed_missing_i

   missing_i_shape_to_*:
     missing_i_shape_to_seg_shape_head
     missing_i_shape_to_seg_shape_tail
*)

Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
Proof.
  intros.
  unfold full, seg.
  unfold indexed_full.
  entailer!.
Qed.

Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
Proof.
  intros.
  unfold undef_full, undef_seg.
  unfold indexed_undef_full.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
Proof.
  intros.
  unfold full_shape, seg_shape.
  unfold indexed_undef_full.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
Proof.
  intros.
  unfold mixed_full, mixed_seg, indexed_full.
  entailer!.
Qed.

Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
Proof.
  intros.
  revert lo hi; induction l; intros; simpl.
  - rewrite seg_empty.
    rewrite mixed_seg_empty.
    entailer!.
  - rewrite seg_unfold.
    rewrite mixed_seg_unfold.
    simpl mixed_at.
    sep_apply IHl.
    entailer!.
Qed.

Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_mixed_seg.
  entailer!.
Qed.

Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
Proof.
  intros.
  revert lo hi; induction l; intros; simpl.
  - rewrite mixed_seg_empty.
    rewrite seg_empty.
    entailer!.
  - rewrite mixed_seg_unfold.
    rewrite seg_unfold.
    simpl mixed_at.
    sep_apply IHl.
    entailer!.
Qed.

Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
Proof.
  intros.
  revert i lo hi; induction l; intros; simpl.
  - rewrite missing_i_empty.
    rewrite mixed_missing_i_empty.
    entailer!.
  - rewrite missing_i_unfold.
    rewrite mixed_missing_i_unfold.
    simpl mixed_at.
    Split; Intros; [Left | Right].
    + sep_apply seg_to_mixed_seg.
      entailer!.
    + sep_apply IHl.
      entailer!.
Qed.

Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
Proof.
  intros.
  revert i lo hi; induction l; intros; simpl.
  - rewrite mixed_missing_i_empty.
    rewrite missing_i_empty.
    entailer!.
  - rewrite mixed_missing_i_unfold.
    rewrite missing_i_unfold.
    simpl mixed_at.
    Split; Intros; [Left | Right].
    + sep_apply mixed_seg_to_seg.
      entailer!.
    + sep_apply IHl.
      entailer!.
Qed.

Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
Proof.
  intros.
  prop_apply undef_seg_valid. Intros.
  rename H into Hle.
  set (len := Z.to_nat (hi - lo)).
  assert (Hlen: len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert lo hi Hle Hlen.
  induction len; intros.
  - assert (hi = lo) by lia.
    subst hi.
    rewrite undef_seg_empty.
    rewrite mixed_seg_empty.
    entailer!.
  - assert (lo < hi) by lia.
    rewrite (undef_seg_unfold x lo hi) by lia.
    replace (Z.to_nat (hi - lo)) with (S len) by lia.
    simpl.
    rewrite (mixed_seg_unfold x lo hi (repeat None len) None).
    simpl mixed_at.
    sep_apply (IHlen (lo + 1) hi); try lia.
    entailer!.
Qed.

Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply undef_seg_to_mixed_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
Proof.
  intros.
  revert lo mid hi ; induction l; intros ; ArraySimplify.
  - split ; entailer!.
  - rewrite (at_shift x lo mid a).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHl lo (mid + 1) hi).
    entailer!.
Qed.

Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
Proof.
  intros.
  revert lo mid hi; induction l; intros; ArraySimplify.
  - split; entailer!.
  - rewrite (mixed_at_shift x lo mid a).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHl lo (mid + 1) hi).
    entailer!.
Qed.

Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite seg_shift.
  entailer!.
Qed.

Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite mixed_seg_shift.
  entailer!.
Qed.

Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
Proof.
  intros.
  unfold undef_seg.
  replace (lo + hi - (lo + mid)) with (hi - mid) by lia.
  set (len := Z.to_nat (hi - mid)).
  assert (len = Z.to_nat (hi - mid)) by lia.
  clearbody len. 
  revert H. revert lo mid hi ; induction len; intros ; simpl.
  - split ; entailer!.
  - rewrite (undef_at_shift x lo mid).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHlen lo (mid + 1) hi).
    entailer!.
    lia.
Qed.

Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite undef_seg_shift.
  entailer!.
Qed.

Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
Proof.
  intros.
  unfold seg_shape.
  replace (lo + hi - (lo + mid)) with (hi - mid) by lia.
  set (len := Z.to_nat (hi - mid)).
  assert (len = Z.to_nat (hi - mid)) by lia.
  clearbody len. 
  revert H. revert lo mid hi ; induction len; intros ; simpl.
  - split ; entailer!.
  - split ; Intros a ; Exists a ;
    rewrite (at_shift x lo mid);
    replace (mid + lo) with (lo + mid) by lia;
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia;
    rewrite (IHlen lo (mid + 1) hi);
    entailer!.
Qed.

Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite seg_shape_shift.
  entailer!.
Qed.

Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi - 
  lo) l.
Proof.
  intros.
  rewrite seg_0_shift.
  unfold seg, full, indexed_full.
  entailer!.
Qed.

Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
Proof.
  intros.
  rewrite mixed_seg_0_shift.
  unfold mixed_seg, mixed_full, indexed_full.
  entailer!.
Qed.

Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  entailer!.
Qed.

Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
Proof.
  intros.
  sep_apply full_to_mixed_seg.
  sep_apply (mixed_seg_to_mixed_full x 0 n (map (@Some A) l)).
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
Proof.
  intros.
  sep_apply undef_full_to_mixed_seg.
  sep_apply (mixed_seg_to_mixed_full x 0 n (repeat None (Z.to_nat n))).
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
Proof.
  intros.
  prop_apply seg_length. Intros.
  revert H ; revert lo; induction l ; intros ; simpl ; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl ; try lia.
    sep_apply cell_to_undef.
    rewrite (undef_seg_unfold x lo hi) ; try lia.
    entailer!.
Qed.

Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
Proof.
  intros.
  prop_apply mixed_seg_length. Intros.
  revert H; revert lo; induction l; intros; simpl; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl; try lia.
    sep_apply mixed_at_to_undef_at.
    rewrite (undef_seg_unfold x lo hi); try lia.
    entailer!.
Qed.

Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
Proof.
  intros.
  prop_apply seg_length. Intros.
  revert H ; revert lo; induction l ; intros ; simpl ; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl ; try lia.
    rewrite (seg_shape_unfold x lo hi) ; try lia.
    Exists a. entailer!.
Qed.

Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  rewrite undef_seg_0_shift.
  unfold undef_seg, undef_full, indexed_undef_full.
  replace (Z.to_nat (hi - lo - 0)) with (Z.to_nat (hi - lo)) by lia.
  entailer!.
Qed.

Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  rewrite seg_shape_0_shift.
  unfold seg_shape, full_shape, indexed_undef_full.
  replace (Z.to_nat (hi - lo - 0)) with (Z.to_nat (hi - lo)) by lia.
  entailer!.
Qed.

Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
Proof.
  intros.
  rewrite missing_i_unfold.
  Split ; try entailer!.
Qed.

Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
Proof.
  intros.
  rewrite mixed_missing_i_unfold.
  Split; try entailer!.
Qed.

Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
Proof.
  intros.
  rewrite undef_missing_i_unfold ; try lia.
  Split ; try entailer!.
Qed.

Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
Proof.
  intros.
  rewrite missing_i_shape_unfold ; try lia.
  Split ; try entailer!.
  Intros x0. entailer!.
Qed.

Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
Proof.
  intros.
  revert lo hi.
  induction l ; simpl ; intros ; ArraySimplify ; Split ; try entailer!.
  prop_apply seg_length. 
  Intros.
  rewrite length_app in H0. simpl in H0. 
  lia.
Qed.

Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
Proof.
  intros.
  revert lo hi.
  induction l; simpl; intros; ArraySimplify; Split;
    unfold mixed_at, at_, undef_at, index_addr; try entailer!.
  prop_apply mixed_seg_length.
  Intros.
  rewrite length_app in H0. simpl in H0.
  lia.
  sep_apply (IHl (lo + 1) hi). destruct a0; cancel.
Qed.

Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
Proof.
  intros.
  unfold undef_missing_i, undef_seg.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  replace (hi - 1 - lo) with (hi - (lo + 1)) by lia.
  simpl. 
  Split ; try entailer!.
  1: replace (Z.to_nat (hi - (lo + 1))) with O by lia.
  1: simpl; entailer!.
  set (len := Z.to_nat (hi - (lo + 1))).
  assert (len = Z.to_nat (hi - (lo + 1))) by lia.
  clearbody len.
  generalize dependent lo. revert hi.
  induction len ; simpl ; intros ; ArraySimplify.
  - entailer!. 
  - Split ; try entailer!.
    1: replace len with O by lia.
    1: simpl; entailer!.
    sep_apply IHlen ; try lia.
    entailer!. 
Qed.

Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
Proof.
  intros.
  unfold missing_i_shape, seg_shape.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  replace (hi - 1 - lo) with (hi - (lo + 1)) by lia.
  simpl.  
  Split ; try entailer!.
  1: replace (Z.to_nat (hi - (lo + 1))) with O by lia.
  1: simpl; entailer!.
  Intros x0.
  set (len := Z.to_nat (hi - (lo + 1))).
  assert (len = Z.to_nat (hi - (lo + 1))) by lia.
  clearbody len.
  generalize dependent lo. revert hi x0.
  induction len ; simpl ; intros ; ArraySimplify.
  - entailer!.
  - Split ; try entailer!.
    1: replace len with O by lia.
    1: simpl; entailer!.
    1: Exists x0; entailer!.
    Intros x1.
    Exists x0.
    sep_apply IHlen ; try lia.
    entailer!.
Qed.

(* Missing-i transitions: pure, mixed, then shape/undef forgetful variants. *)

Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
Proof.
  intros.
  prop_apply missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l ; simpl ; intros ; ArraySimplify. 
  + entailer!.
  + Split ; Intros ; rewrite undef_missing_i_unfold ; try lia ; [Left | Right].
    * sep_apply seg_to_undef_seg.
      entailer!. 
    * sep_apply IHl.
      sep_apply cell_to_undef.
      entailer!.
      lia.
Qed.

Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
Proof.
  intros.
  prop_apply mixed_missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l; simpl; intros; ArraySimplify.
  + entailer!.
  + Split; Intros; rewrite undef_missing_i_unfold; try lia; [Left | Right].
    * sep_apply mixed_seg_to_undef_seg.
      entailer!.
    * sep_apply IHl.
      sep_apply mixed_at_to_undef_at.
      entailer!.
      lia.
Qed.

Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
Proof.
  intros.
  set (len := Z.to_nat (hi - lo)).
  assert (Hlen: len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert i lo hi Hlen.
  induction len; intros.
  - unfold undef_missing_i, mixed_missing_i.
    rewrite <- Hlen.
    simpl.
    entailer!.
  - assert (lo < hi) by lia.
    rewrite (undef_missing_i_unfold x i lo hi) by lia.
    replace (Z.to_nat (hi - lo)) with (S len) by lia.
    simpl.
     assert (Htail: len = Z.to_nat (hi - (lo + 1))) by lia.
     Split ; Intros.
     1: rewrite (mixed_missing_i_unfold x i lo hi (repeat None len) None);
       simpl mixed_at;
       Left;
       rewrite Htail;
       sep_apply undef_seg_to_mixed_seg;
       entailer!.
     rewrite (mixed_missing_i_unfold x i lo hi (repeat None len) None).
     simpl mixed_at.
     Right.
     sep_apply (IHlen i (lo + 1) hi Htail).
    entailer!.
Qed.

Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
Proof.
  intros.
  prop_apply missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l ; simpl ; intros ; ArraySimplify.
  + entailer!.
  + Split ; Intros ; rewrite missing_i_shape_unfold ; try lia ; [Left | Right].
    * sep_apply seg_to_seg_shape.
      entailer!.
    * sep_apply IHl.
      Exists a.
      entailer!.
      lia.
Qed.

(* Full/segment transitions: preserve information first, then forget to undef/shape. *)

Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!. 
Qed.

Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  entailer!.
Qed.

Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_undef_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  entailer!.
Qed.

Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_seg_shape.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.  
Qed.

Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
Proof.
  intros x lo hi.
  unfold seg_shape.
  remember (Z.to_nat (hi - lo)) as n eqn:Hn.
  revert lo hi Hn.
  induction n as [|n IH]; intros lo hi Hn.
  - simpl indexed_undef_seg. Intros.
    Exists (@nil A). unfold seg. simpl indexed_seg. entailer!.
    rewrite Zlength_nil. lia.
  - simpl indexed_undef_seg. Intros a.
    sep_apply (IH (lo + 1) hi ltac:(lia)).
    Intros l. Exists (a :: l).
    unfold seg. simpl indexed_seg.
    entailer!. rewrite Zlength_cons. lia.
Qed.

Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
Proof.
  intros x n.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_seg. Intros l. Exists l.
  unfold full. entailer!.
Qed.

(* Split & Merge Lemmas  *)

(* Split/merge lemma families, grouped by source prefix.
   seg_split_to_*:
     seg_split_to_missing_i
     seg_split_to_seg

   full_split_to_*:
     full_split_to_missing_i
     full_split_to_seg
     full_split_to_full

   mixed_seg_split_to_*:
     mixed_seg_split_to_mixed_missing_i
     mixed_seg_split_to_undef_missing_i
     mixed_seg_split_to_mixed_seg

   mixed_full_split_to_*:
     mixed_full_split_to_mixed_missing_i
     mixed_full_split_to_undef_missing_i
     mixed_full_split_to_mixed_seg
     mixed_full_split_to_mixed_full

   undef_seg_split_to_*:
     undef_seg_split_to_undef_missing_i
     undef_seg_split_to_undef_seg

   undef_full_split_to_*:
     undef_full_split_to_undef_missing_i
     undef_full_split_to_undef_seg
     undef_full_split_to_undef_full

   seg_shape_split_to_*:
     seg_shape_split_to_missing_i_shape
     seg_shape_split_to_seg_shape

   full_shape_split_to_*:
     full_shape_split_to_missing_i_shape
     full_shape_split_to_seg_shape
     full_shape_split_to_full_shape

   missing_i_merge_to_*:
     missing_i_merge_to_seg
     missing_i_merge_to_full

   mixed_missing_i_merge_to_*:
     mixed_missing_i_merge_to_mixed_seg
     mixed_missing_i_merge_to_mixed_full
     mixed_missing_i_merge_to_undef_seg
     mixed_missing_i_merge_to_undef_full

   undef_missing_i_merge_to_*:
     undef_missing_i_merge_to_undef_seg
     undef_missing_i_merge_to_undef_full

   missing_i_shape_merge_to_*:
     missing_i_shape_merge_to_seg_shape
     missing_i_shape_merge_to_full_shape

   seg_merge_to_*:
     seg_merge_to_seg
     seg_merge_to_full

   mixed_seg_merge_to_*:
     mixed_seg_merge_to_mixed_seg
     mixed_seg_merge_to_mixed_full

   undef_seg_merge_to_*:
     undef_seg_merge_to_undef_seg
     undef_seg_merge_to_undef_full

   seg_shape_merge_to_*:
     seg_shape_merge_to_seg_shape
     seg_shape_merge_to_full_shape

   full_merge_to_*:
     full_merge_to_full

   mixed_full_merge_to_*:
     mixed_full_merge_to_mixed_full

   undef_full_merge_to_*:
     undef_full_merge_to_undef_full

   full_shape_merge_to_*:
     full_shape_merge_to_full_shape
*)

(* Pure and mixed split/merge rules that preserve concrete element information. *)

Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- cell (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
Proof.
  intros.
  revert H.
  rename m into hi.
  revert lo; induction l; intros; simpl; ArraySimplify.
  + entailer!.
  + pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - Right.
      sep_apply IHl; [ | lia ].
      rewrite Znth_cons by lia.
      replace (n - (lo + 1)) with (n - lo - 1) by lia.
      entailer!.
    - Left.
      subst n.
      replace (lo - lo) with 0 by lia.
      entailer!.
Qed. 

Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- cell (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (seg_split_to_missing_i x 0 n m l a) ; eauto.
  replace (n - 0) with n by lia.
  entailer!.
Qed. 

Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
Proof.
  intros.
  unfold mixed_seg, mixed_missing_i.
  eapply store_array_rec_split_to_missing_i.
  eauto.
Qed.

Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_seg_split_to_mixed_missing_i x 0 n m l a); eauto.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma missing_i_merge_to_seg: forall x lo n m a (l: list A),
  lo <= n < m -> 
  cell (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  revert H.
  revert lo n m.
  induction l; intros; simpl ; ArraySimplify ; try entailer!.
  Split ; try entailer!.
  - subst n.
    replace (lo - lo) with 0 by lia.
    simpl.
    entailer!.
  - sep_apply IHl; [ | lia ].
    rewrite replace_Znth_cons by lia.
    replace (n - (lo + 1)) with (n - lo - 1) by lia.
    ArraySimplify.
    entailer!.
Qed.

Lemma missing_i_merge_to_full: forall x n m a (l: list A),
  0 <= n < m -> 
  cell (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
Proof.
  intros.
  sep_apply (missing_i_merge_to_seg x 0 n m a l) ; eauto.
  sep_apply seg_to_full.
  replace (n - 0) with n by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_mixed_seg: forall x lo n m a (l: list (option A)),
  lo <= n < m -> 
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  unfold mixed_seg, mixed_missing_i.
  eapply store_array_missing_i_merge_to_rec.
  eauto.
Qed.

Lemma mixed_missing_i_merge_to_mixed_full: forall x n m a (l: list (option A)),
  0 <= n < m -> 
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
Proof.
  intros.
  sep_apply (mixed_missing_i_merge_to_mixed_seg x 0 n m a l); eauto.
  sep_apply mixed_seg_to_mixed_full.
  replace (n - 0) with n by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- undef_cell (x + n * sizeA) ** undef_missing_i x n lo m.
Proof.
  intros.
  unfold undef_seg, undef_missing_i.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi; induction len; intros; simpl.
  + entailer!.
  + pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - Right. entailer!.
      sep_apply (IHlen (lo + 1) n hi) ; eauto ; try lia.
      entailer!.
    - Left.
      subst n. entailer!.
Qed.

Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_missing_i x 0 n m) ; eauto.
  entailer!.
Qed. 

Lemma undef_missing_i_merge_to_undef_seg: forall x lo n m,
  lo <= n < m -> 
  undef_cell (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
Proof.
  intros.
  unfold undef_seg, undef_missing_i.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi.
  induction len; intros; simpl ; try entailer!.
  Split ; try entailer!.
  - subst n.
    replace (lo - lo) with 0 by lia.
    simpl.
    entailer!.
  - sep_apply (IHlen (lo + 1) n hi) ; try lia.
    entailer!.
Qed.

Lemma undef_missing_i_merge_to_undef_full: forall x n m,
  0 <= n < m -> 
  undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
Proof.
  intros.
  sep_apply (undef_missing_i_merge_to_undef_seg x 0 n m) ; eauto.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

(* Forgetful mixed split/merge rules that drop element values to undef arrays. *)

Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- undef_cell (x + n * sizeA) ** undef_missing_i x n lo m.
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_missing_i x lo n m); eauto.
  entailer!.
Qed.

Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m.
Proof.
  intros.
  sep_apply mixed_full_to_undef_full.
  sep_apply (undef_full_split_to_undef_missing_i x n m); eauto.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_undef_seg: forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
Proof.
  intros.
  sep_apply mixed_at_to_undef_at.
  sep_apply mixed_missing_i_to_undef_missing_i.
  sep_apply (undef_missing_i_merge_to_undef_seg x lo n m); eauto.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_undef_full: forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
Proof.
  intros.
  sep_apply (mixed_missing_i_merge_to_undef_seg x 0 n m a l); eauto.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, cell (x + n * sizeA) a ** missing_i_shape x n lo m.
Proof.
  intros.
  unfold seg_shape, missing_i_shape.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi; induction len; intros; simpl.
  + entailer!.
  + Intros a.
    pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - sep_apply (IHlen (lo + 1) n hi) ; eauto ; try lia.
      Intros a0. Exists a0.
      Right. entailer!. Exists a.
      entailer!.
    - Exists a. Left.
      subst n.
       entailer!.
Qed.

Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, cell (x + n * sizeA) a ** missing_i_shape x n 0 m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (seg_shape_split_to_missing_i_shape x 0 n m) ; eauto.
  entailer!.
Qed. 

Lemma missing_i_shape_merge_to_seg_shape: forall x lo n m a,
  lo <= n < m -> 
  cell (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
Proof.
  intros.
  unfold seg_shape, missing_i_shape.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi.
  induction len; intros; simpl ; try entailer!.
  Split ; try entailer!.
  - subst n. Exists a. entailer!.
  - Intros x0.
    sep_apply (IHlen (lo + 1) n hi) ; try lia.
    Exists x0.
    entailer!.
Qed.

Lemma missing_i_shape_merge_to_full_shape: forall x n m a,
  0 <= n < m -> 
  cell (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
Proof.
  intros.
  sep_apply (missing_i_shape_merge_to_seg_shape x 0 n m) ; eauto.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
Proof.
  intros.
  generalize dependent lo. revert mid hi.
  induction l; intros ; ArraySimplify.
  - do 2 rewrite Zsublist_of_nil. 
    ArraySimplify.
    entailer!. 
  - prop_apply seg_length. Intros.
    destruct (Z_lt_ge_dec mid (lo + 1)).
    + assert (mid = lo) by lia; subst mid.
      rewrite Zsublist_nil by lia. 
      replace (lo - lo) with 0 by lia.
      rewrite sublist_cons1 ; try lia.
      ArraySimplify.
      rewrite sublist_self.
      entailer!.
      rewrite Zlength_correct. lia.
    + rewrite sublist_cons1 by lia.
      rewrite sublist_cons2; try lia.
      2 :{
        rewrite Zlength_correct. simpl. lia. 
      }
      replace (mid - lo - 1) with (mid - (lo + 1)) by lia.
      replace (hi - lo - 1) with (hi - (lo + 1)) by lia.
      sep_apply (IHl mid) ; try lia.
      ArraySimplify.
      entailer!.
Qed.

Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
Proof.
  intros.
  unfold undef_seg.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - assert (mid = lo) by lia. 
    subst. 
    entailer!.
  - apply IHlen1; lia.
Qed.

Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
Proof.
  intros.
  unfold seg_shape.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - assert (mid = lo) by lia. 
    subst. 
    entailer!.
  - Intros x0. Exists x0.
    sep_apply IHlen1 ; eauto ; try lia.
    entailer!.
Qed.

Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
Proof.
  intros.
  generalize dependent lo. revert mid hi.
  induction l; intros; ArraySimplify.
  - do 2 rewrite Zsublist_of_nil.
    ArraySimplify.
    entailer!.
  - prop_apply mixed_seg_length. Intros.
    destruct (Z_lt_ge_dec mid (lo + 1)).
    + assert (mid = lo) by lia; subst mid.
      rewrite Zsublist_nil by lia.
      replace (lo - lo) with 0 by lia.
      rewrite sublist_cons1; try lia.
      ArraySimplify.
      rewrite sublist_self.
      entailer!.
      rewrite Zlength_correct. lia.
    + rewrite sublist_cons1 by lia.
      rewrite sublist_cons2; try lia.
      2 : {
        rewrite Zlength_correct. simpl. lia.
      }
      replace (mid - lo - 1) with (mid - (lo + 1)) by lia.
      replace (hi - lo - 1) with (hi - (lo + 1)) by lia.
      sep_apply (IHl mid); try lia.
      ArraySimplify.
      entailer!.
Qed.

Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--  
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (seg_split_to_seg x 0 n m l) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_seg_split_to_mixed_seg x 0 n m l); try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--  
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
Proof.
  intros.
  sep_apply full_split_to_seg ; eauto.
  sep_apply seg_to_full. 
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply seg_to_full.
Qed.

Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
Proof.
  intros.
  sep_apply mixed_full_split_to_mixed_seg; eauto.
  sep_apply mixed_seg_to_mixed_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply mixed_seg_to_mixed_full.
Qed.

Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--  
  undef_seg x 0 n ** undef_seg x n m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_seg x 0 n m) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--  
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
Proof.
  intros.
  sep_apply undef_full_split_to_undef_seg ; eauto.
  sep_apply undef_seg_to_undef_full. 
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply undef_seg_to_undef_full.
Qed.

Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--  
  seg_shape x 0 n ** seg_shape x n m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (seg_shape_split_to_seg_shape x 0 n m) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--  
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
Proof.
  intros.
  sep_apply full_shape_split_to_seg_shape ; eauto.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply seg_shape_to_full_shape.
Qed.

Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
Proof.
  intros.
  generalize dependent lo. revert mid hi l2.
  induction l1; intros ; ArraySimplify. 
  - rewrite app_nil_l.
    Intros. subst.
    entailer!.
  - simpl. ArraySimplify.
    entailer!.
    prop_apply seg_length. Intros.
    apply IHl1. lia. 
Qed. 

Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
Proof.
  intros.
  generalize dependent lo. revert mid hi l2.
  induction l1; intros; ArraySimplify.
  - rewrite app_nil_l.
    Intros. subst.
    entailer!.
  - simpl. ArraySimplify.
    entailer!.
    prop_apply mixed_seg_length. Intros.
    apply IHl1. lia.
Qed.

Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
Proof.
  intros.
   unfold undef_seg.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!. 
  - subst.
    entailer!.
  - apply IHlen1; lia.
Qed.

Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
Proof.
  intros.
  unfold seg_shape.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - subst. 
    entailer!.
  - Intros x0. Exists x0.
    sep_apply IHlen1 ; eauto ; try lia.
    entailer!.
Qed.

Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
Proof.
  intros.
  sep_apply seg_merge_to_seg ; eauto.
  sep_apply seg_to_full.
  entailer!.
Qed.

Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
Proof.
  intros.
  sep_apply mixed_seg_merge_to_mixed_seg; eauto.
  sep_apply mixed_seg_to_mixed_full.
  entailer!.
Qed.

Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (full_to_seg (x + n * sizeA)).
  rewrite <- seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (seg_merge_to_full x 0 n m) ; eauto.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** cell (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
Proof.
  intros x n l a Hn Hlen.
  eapply derivable1_trans with
    (y := full x n l ** full (x + n * sizeA) 1 [a]).
  - rewrite full_unfold, seg_empty. entailer!.
  - pose proof (full_merge_to_full x n (n + 1) l [a] ltac:(lia)) as Hmerge.
    replace (n + 1 - n) with 1 in Hmerge by lia.
    exact Hmerge.
Qed.

Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
Proof.
  intros x i lo hi l a.
  revert i lo hi.
  induction l as [|v l IH]; intros i lo hi Hi Hlen.
  - rewrite Zlength_nil in Hlen. lia.
  - rewrite missing_i_unfold. Split; Intros.
    + subst i. replace (lo - lo) with 0 by lia.
      change (seg x (lo + 1) hi l |-- missing_i x lo lo hi (a :: l)).
      rewrite missing_i_unfold. Left. entailer!.
    + rewrite replace_Znth_cons by lia.
      rewrite missing_i_unfold. Right.
      replace (i - lo - 1) with (i - (lo + 1)) by lia.
      sep_apply (IH i (lo + 1) hi ltac:(lia)
        ltac:(rewrite Zlength_cons in Hlen; lia)).
      entailer!.
Qed.

Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_full_to_mixed_seg (x + n * sizeA)).
  rewrite <- mixed_seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (mixed_seg_merge_to_mixed_full x 0 n m); eauto.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply undef_seg_merge_to_undef_seg ; eauto.
  sep_apply undef_seg_to_undef_full.
  entailer!.
Qed.

Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_full_to_undef_seg (x + n * sizeA)).
  rewrite <- undef_seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (undef_seg_merge_to_undef_seg x 0 n m) ; eauto.
  replace (Z.to_nat n + Z.to_nat (m - n))%nat with (Z.to_nat m) by lia.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply seg_shape_merge_to_seg_shape ; eauto.
  sep_apply seg_shape_to_full_shape.
  entailer!.
Qed.

Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (full_shape_to_seg_shape (x + n * sizeA)).
  rewrite <- seg_shape_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (seg_shape_merge_to_seg_shape x 0 n m) ; eauto.
  replace (Z.to_nat n + Z.to_nat (m - n))%nat with (Z.to_nat m) by lia.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
Proof.
  intros.
  unfold seg_shape , undef_seg.
  set (len := Z.to_nat (hi - lo)).
  clearbody len.
  revert lo hi.
  induction len ; simpl ; intros ; ArraySimplify ; try entailer!.
  Intros x0.
  unfold at_, undef_at.
  sep_apply cell_to_undef.
  entailer!.
Qed.

Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

(** Predicate to align *)

Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  unfold undef_seg.
  set (n := Z.to_nat (hi - lo)).
  assert (n = Z.to_nat (hi - lo)) by lia.
  clearbody n.
  generalize dependent lo. revert hi.
  induction n; intros; simpl; try entailer!.
  - replace ((hi - lo) * sizeA) with 0 by lia.
    unfold store_align_n. Exists nil.
    simpl. entailer!. constructor.
  - sep_apply IHn ; try lia.
    sep_apply undef_cell_to_align.
    sep_apply (store_align_merge sizeA ((hi - (lo + 1)) * sizeA)).
    replace (sizeA + (hi - (lo + 1)) * sizeA) with ((hi - lo) * sizeA) by lia.
    entailer!.
Qed.

Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
Proof.
  intros.
  sep_apply seg_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  sep_apply seg_shape_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply undef_seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
Proof.
  intros.
  unfold undef_full, indexed_undef_full.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - entailer!.
  - replace (Z.to_nat n) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
Proof.
  intros.
  unfold full_shape, indexed_undef_full.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - entailer!.
  - replace (Z.to_nat n) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

(** Predicate byte-length range with the address-space-sized upper bound *)

Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply mixed_seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply undef_seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply seg_shape_to_align.
  - apply store_align_n_range.
Qed.

Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply full_to_align.
  - apply store_align_n_range.
Qed.

Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply mixed_full_to_align.
  - apply store_align_n_range.
Qed.

Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply undef_full_to_align.
  - apply store_align_n_range.
Qed.

Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply full_shape_to_align.
  - apply store_align_n_range.
Qed.

End ArrayLib. 

(** Parameterized counterpart of [ArrayLib].  Keep the marked proof body
    mechanically identical to the functor body; scripts/check_generic_array_api.ps1
    checks this invariant, including every public predicate and theorem.  The
    law record keeps separation-logic assumptions out of the local proof search
    context; definitions and structural lemmas do not require that record. *)
Module GenericArrayLib.
Definition CellLaws {A : Type} :=
  @ArrayCellLawData.CellLawSpec A Assertion derivable1 store_align_n.
(** These are aliases for the complete canonical symbols, not function
    wrappers or partially applied constructor notations.  Thus qualified
    record literals and constructor patterns retain their record metadata,
    without adding fresh inductive aliases to functor signatures. *)
Notation Build_CellLaws := ArrayCellLawData.Build_CellLaws.
Notation laws_cell_to_undef := ArrayCellLawData.laws_cell_to_undef.
Notation laws_cell_to_align := ArrayCellLawData.laws_cell_to_align.
Notation laws_undef_cell_to_align := ArrayCellLawData.laws_undef_cell_to_align.
Section Cells.
Context {A : Type}.
Variable sizeA : Z.
Variable cell : addr -> A -> Assertion.
Variable undef_cell : addr -> Assertion.
Variable laws : CellLaws sizeA cell undef_cell.
Definition cell_to_undef := laws_cell_to_undef sizeA cell undef_cell laws.
Definition cell_to_align := laws_cell_to_align sizeA cell undef_cell laws.
Definition undef_cell_to_align := laws_undef_cell_to_align sizeA cell undef_cell laws.

(* BEGIN GENERIC ARRAY CANONICAL BODY *)
Definition index_addr (base i : Z) : addr :=
  base + i * sizeA.

Definition at_ (base i : Z) (a : A) : Assertion :=
  cell (index_addr base i) a.

Definition undef_at (base i : Z) : Assertion :=
  undef_cell (index_addr base i).

Definition mixed_at (x : addr) (lo : Z) (a : option A) :=
  match a with
    | Some v => at_ x lo v
    | None => undef_at x lo
  end.

Definition seg x lo hi (l : list A): Assertion :=
  indexed_seg (at_ x) lo hi l.

Definition missing_i x i lo hi (l : list A): Assertion :=
  indexed_missing_i (at_ x) i lo hi l.

Definition missing x holes lo hi (l : list A) : Assertion :=
  indexed_missing A (at_ x) holes lo hi l.

Lemma missing_empty x lo hi l : missing x [] lo hi l --||-- seg x lo hi l.
Proof. apply indexed_missing_empty. Qed.

Lemma missing_singleton x i lo hi l :
  lo <= i < hi -> missing x [i] lo hi l --||-- missing_i x i lo hi l.
Proof. apply indexed_missing_singleton. Qed.

Lemma missing_split x holes lo hi i l default :
  lo <= i < hi -> ~ In i holes ->
  missing x holes lo hi l |--
  cell (x + i * sizeA) (Znth (i - lo) l default) **
  missing x (i :: holes) lo hi l.
Proof. apply (indexed_missing_split A (at_ x)). Qed.

Lemma missing_merge x holes lo hi i a l :
  lo <= i < hi -> ~ In i holes ->
  cell (x + i * sizeA) a ** missing x (i :: holes) lo hi l |--
  missing x holes lo hi (replace_Znth (i - lo) a l).
Proof. apply (indexed_missing_merge A (at_ x)). Qed.

Definition full x n (l : list A): Assertion :=
  indexed_full (at_ x) n l.

Definition undef_seg x lo hi : Assertion :=
  indexed_undef_seg (undef_at x) lo hi (Z.to_nat (hi - lo)).

Definition undef_missing_i x i lo hi : Assertion :=
  indexed_undef_missing_i (undef_at x) i lo hi (Z.to_nat (hi - lo)).

Definition undef_full x n : Assertion :=
  indexed_undef_full (undef_at x) n.

Definition seg_shape x lo hi : Assertion :=
  indexed_undef_seg (fun i => EX a, at_ x i a) lo hi (Z.to_nat (hi - lo)).

Definition missing_i_shape x i lo hi : Assertion :=
  indexed_undef_missing_i
    (fun j => EX a, at_ x j a) i lo hi (Z.to_nat (hi - lo)).

Definition full_shape x n : Assertion :=
  indexed_undef_full (fun i => EX a, at_ x i a) n.

Definition mixed_seg x lo hi (l : list (option A)) : Assertion :=
  indexed_seg (mixed_at x) lo hi l.

Definition mixed_missing_i x i lo hi (l : list (option A)) : Assertion :=
  indexed_missing_i (mixed_at x) i lo hi l.

Definition mixed_full x n (l : list (option A)) : Assertion :=
  indexed_full (mixed_at x) n l.

Lemma at_addr : forall base i a,
  at_ base i a --||-- cell (base + i * sizeA) a.
Proof. intros. reflexivity. Qed.

Lemma undef_at_addr : forall base i,
  undef_at base i --||-- undef_cell (base + i * sizeA).
Proof. intros. reflexivity. Qed.

Lemma at_zero : forall base a,
  at_ base 0 a --||-- cell base a.
Proof.
  intros.
  unfold at_, index_addr.
  replace (base + 0 * sizeA) with base by ring.
  reflexivity.
Qed.

Lemma undef_at_zero : forall base,
  undef_at base 0 --||-- undef_cell base.
Proof.
  intros.
  unfold undef_at, index_addr.
  replace (base + 0 * sizeA) with base by ring.
  reflexivity.
Qed.

Lemma mixed_at_to_undef_at : forall x lo a,
  mixed_at x lo a |-- undef_cell (x + lo * sizeA).
Proof.
  intros.
  destruct a; simpl.
  + apply cell_to_undef.
  + entailer!.
Qed.

Lemma at_shift : forall base n i a,
  at_ (base + n * sizeA) i a --||-- at_ base (n + i) a.
Proof.
  intros.
  unfold at_, index_addr.
  replace (base + n * sizeA + i * sizeA)
    with (base + (n + i) * sizeA) by ring.
  reflexivity.
Qed.

Lemma undef_at_shift : forall base n i,
  undef_at (base + n * sizeA) i --||-- undef_at base (n + i).
Proof.
  intros.
  unfold undef_at, index_addr.
  replace (base + n * sizeA + i * sizeA)
    with (base + (n + i) * sizeA) by ring.
  reflexivity.
Qed.

Lemma mixed_at_shift : forall x n lo a,
  mixed_at (x + n * sizeA) lo a --||-- mixed_at x (lo + n) a.
Proof.
  intros.
  destruct a; simpl.
  + replace (lo + n) with (n + lo) by lia.
    apply at_shift.
  + replace (lo + n) with (n + lo) by lia.
    apply undef_at_shift.
Qed.

(** length Lemmas *)

Lemma seg_length: forall x lo hi (l : list A),
  seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  revert lo; induction l; unfold seg ; simpl ; intros.
  + entailer!.
  + prop_apply IHl.
    entailer!.
Qed.

Lemma seg_Zlength: forall x lo hi (l : list A),
  seg x lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  prop_apply seg_length.
  Intros.
  rewrite Zlength_correct.
  entailer!.
Qed.

Lemma seg_nil : forall x lo (l : list A),
  seg x lo lo l |-- “ l = nil ” && emp.
Proof.
  intros.
  prop_apply seg_length.
  Intros.
  destruct l ; simpl in * ; try entailer!.
Qed.

Lemma seg_single : forall x lo a,
  cell (x + lo * sizeA) a |-- seg x lo (lo + 1) (a :: nil).
Proof.
  intros.
  unfold seg.
  simpl.
  entailer!.
Qed.

Lemma mixed_seg_single : forall x lo a,
  mixed_at x lo a |-- mixed_seg x lo (lo + 1) (a :: nil).
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  entailer!.
Qed.

Lemma undef_seg_single: forall x lo,
  undef_cell (x + lo * sizeA) |-- undef_seg x lo (lo + 1).
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (lo + 1 - lo)) with 1%nat by lia.
  simpl.
  entailer!.
Qed.

Lemma seg_shape_single : forall x lo a,
  cell (x + lo * sizeA) a |-- seg_shape x lo (lo + 1).
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (lo + 1 - lo)) with 1%nat by lia.
  simpl.
  Exists a.
  entailer!.
Qed.

Lemma full_length: forall x n (l : list A),
  full x n l |-- “ Z.of_nat (length l) = n ”.
Proof.
  intros.
  unfold full.
  prop_apply seg_length.
  entailer!.
Qed.

Lemma full_Zlength: forall x n (l : list A),
  full x n l |-- “ Zlength l = n ”.
Proof.
  intros. rewrite Zlength_correct.
  apply full_length.
Qed.

Lemma mixed_seg_length: forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_length.
Qed.

Lemma mixed_seg_Zlength: forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_Zlength.
Qed.

Lemma mixed_seg_nil : forall x lo (l : list (option A)),
  mixed_seg x lo lo l |-- “ l = nil ” && emp.
Proof.
  intros.
  unfold mixed_seg.
  apply store_array_rec_nil.
Qed.

Lemma mixed_full_length: forall x n (l : list (option A)),
  mixed_full x n l |-- “ Z.of_nat (length l) = n ”.
Proof.
  intros.
  unfold mixed_full.
  apply store_array_length.
Qed.

Lemma mixed_full_Zlength: forall x n (l : list (option A)),
  mixed_full x n l |-- “ Zlength l = n ”.
Proof.
  intros. rewrite Zlength_correct.
  apply mixed_full_length.
Qed.

Lemma mixed_missing_i_length: forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold mixed_missing_i.
  apply store_array_missing_i_rec_length.
Qed.

Lemma mixed_missing_i_Zlength: forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold mixed_missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

Lemma missing_i_length: forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Z.of_nat (length l) = hi - lo ”.
Proof.
  intros.
  unfold missing_i.
  apply store_array_missing_i_rec_length.
Qed.

Lemma missing_i_Zlength: forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- “ Zlength l = hi - lo ”.
Proof.
  intros.
  unfold missing_i.
  apply store_array_missing_i_rec_Zlength.
Qed.

(* Basic Properties *)

Lemma seg_valid : forall x lo hi l,
  seg x lo hi l |-- “ lo <= hi ”.
Proof.
  intros.
  unfold seg.
  prop_apply store_array_rec_length.
  entailer!.
Qed.

Lemma mixed_seg_valid : forall x lo hi l,
  mixed_seg x lo hi l |-- “ lo <= hi ”.
Proof.
  intros.
  prop_apply mixed_seg_length.
  entailer!.
Qed.

Lemma undef_seg_valid : forall x lo hi,
  undef_seg x lo hi |-- “ lo <= hi ”.
Proof.
  intros.
  unfold undef_seg.
  destruct (Z_le_gt_dec lo hi) as [H | H].
  - entailer!.
  - replace (Z.to_nat (hi - lo)) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma seg_shape_valid : forall x lo hi,
  seg_shape x lo hi |-- “ lo <= hi ”.
Proof.
  intros.
  unfold seg_shape.
  destruct (Z_le_gt_dec lo hi) as [H | H].
  - entailer!.
  - replace (Z.to_nat (hi - lo)) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma seg_empty : forall x lo hi,
  seg x lo hi nil --||-- “ hi = lo ” && emp.
Proof.
  intros.
  unfold seg.
  simpl.
  split ; entailer!.
Qed.

Lemma mixed_seg_empty : forall x lo hi,
  mixed_seg x lo hi nil --||-- “ hi = lo ” && emp.
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  split; entailer!.
Qed.

Lemma undef_seg_empty : forall x lo,
  undef_seg x lo lo --||-- emp.
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma seg_shape_empty : forall x lo,
  seg_shape x lo lo --||-- emp.
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma seg_unfold : forall x lo hi (l : list A) a,
  seg x lo hi (a :: l) --||-- cell (x + lo * sizeA) a ** seg x (lo + 1) hi l.
Proof.
  intros.
  unfold seg.
  simpl.
  entailer!.
Qed.

Lemma mixed_seg_unfold : forall x lo hi (l : list (option A)) a,
  mixed_seg x lo hi (a :: l) --||--
  (match a with Some v => cell (x + lo * sizeA) v
              | None => undef_cell (x + lo * sizeA) end) **
  mixed_seg x (lo + 1) hi l.
Proof.
  intros.
  unfold mixed_seg.
  simpl.
  entailer!.
Qed.

Lemma undef_seg_unfold : forall x lo hi,
  lo < hi ->
  undef_seg x lo hi --||-- undef_cell (x + lo * sizeA) ** undef_seg x (lo + 1) hi.
Proof.
  intros.
  unfold undef_seg.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  entailer!.
Qed.

Lemma seg_shape_unfold : forall x lo hi,
  lo < hi ->
  seg_shape x lo hi --||-- EX a, cell (x + lo * sizeA) a ** seg_shape x (lo + 1) hi.
Proof.
  intros.
  unfold seg_shape.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  split ;
  entailer!.
Qed.

Lemma missing_i_empty : forall x i lo hi,
  missing_i x i lo hi nil --||-- “ False ” .
Proof.
  intros.
  unfold missing_i.
  simpl.
  entailer!.
Qed.

Lemma mixed_missing_i_empty : forall x i lo hi,
  mixed_missing_i x i lo hi nil --||-- “ False ”.
Proof.
  intros.
  unfold mixed_missing_i.
  simpl.
  entailer!.
Qed.

Lemma undef_missing_i_empty : forall x i lo,
  undef_missing_i x i lo lo |-- “ False ” .
Proof.
  intros.
  unfold undef_missing_i.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_shape_empty : forall x i lo,
  missing_i_shape x i lo lo --||-- “ False ” .
Proof.
  intros.
  unfold missing_i_shape, seg_shape, at_, index_addr.
  replace (Z.to_nat (lo - lo)) with O by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_unfold : forall x i lo hi (l : list A) a,
  missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && seg x (lo + 1) hi l ||
   “ i > lo ” && cell (x + lo * sizeA) a ** missing_i x i (lo + 1) hi l.
Proof.
  intros.
  unfold missing_i.
  simpl.
  entailer!.
Qed.

Lemma mixed_missing_i_unfold : forall x i lo hi (l : list (option A)) a,
  mixed_missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && mixed_seg x (lo + 1) hi l ||
   “ i > lo ” && mixed_at x lo a ** mixed_missing_i x i (lo + 1) hi l.
Proof.
  intros.
  unfold mixed_missing_i.
  simpl.
  entailer!.
Qed.

Lemma undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  undef_missing_i x i lo hi --||--
   “ i = lo ” && undef_seg x (lo + 1) hi ||
   “ i > lo ” && undef_cell (x + lo * sizeA) ** undef_missing_i x i (lo + 1) hi.
Proof.
  intros.
  unfold undef_missing_i.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  entailer!.
Qed.

Lemma missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  missing_i_shape x i lo hi --||--
   “ i = lo ” && seg_shape x (lo + 1) hi ||
   “ i > lo ” && (EX a, cell (x + lo * sizeA) a) ** missing_i_shape x i (lo + 1) hi.
Proof.
  intros.
  unfold missing_i_shape, seg_shape, at_, index_addr.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  simpl.
  split ; entailer!.
Qed.

Lemma full_empty : forall x n,
  full x n nil --||-- “ n = 0 ” && emp.
Proof.
  intros.
  unfold full, indexed_full.
  simpl.
  split; entailer!.
Qed.

Lemma mixed_full_empty : forall x n,
  mixed_full x n nil --||-- “ n = 0 ” && emp.
Proof.
  intros.
  unfold mixed_full, indexed_full.
  simpl.
  split; entailer!.
Qed.

Lemma undef_full_empty : forall x,
  undef_full x 0 --||-- emp.
Proof.
  intros.
  unfold undef_full, indexed_undef_full.
  simpl.
  split; entailer!.
Qed.

Lemma full_shape_empty : forall x,
  full_shape x 0 --||-- emp.
Proof.
  intros.
  unfold full_shape, indexed_undef_full.
  simpl.
  split; entailer!.
Qed.

Lemma full_unfold : forall x n (l : list A) a,
  full x n (a :: l) --||-- cell x a ** seg x 1 n l.
Proof.
  intros.
  unfold full, indexed_full.
  simpl.
  rewrite at_zero.
  entailer!.
Qed.

Lemma mixed_full_unfold : forall x n (l : list (option A)) a,
  mixed_full x n (a :: l) --||-- mixed_at x 0 a ** mixed_seg x 1 n l.
Proof.
  intros.
  unfold mixed_full, mixed_seg, indexed_full.
  simpl.
  entailer!.
Qed.

Lemma undef_full_unfold : forall x n (l : list A),
  n >= 0 ->
  undef_full x (n + 1) --||-- undef_cell x ** undef_seg x 1 (n + 1).
Proof.
  intros.
  unfold undef_full, indexed_undef_full, undef_seg.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  simpl.
  rewrite undef_at_zero.
  replace (Z.to_nat (n + 1 - 1)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma full_shape_unfold : forall x n (l : list A),
  n >= 0 ->
  full_shape x (n + 1) --||-- EX a, cell x a ** seg_shape x 1 (n + 1).
Proof.
  intros.
  unfold full_shape, seg_shape, indexed_undef_full.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  simpl.
  unfold at_, index_addr.
  simpl. rewrite Z.add_0_r.
  replace (Z.to_nat (n + 1 - 1)) with (Z.to_nat n) by lia.
  split ; entailer!.
Qed.

Ltac ArraySimplify :=
  repeat progress (
    match goal with
      | |- context [seg ?x ?lo ?hi nil] => rewrite (seg_empty x lo hi)
      | |- context [mixed_seg ?x ?lo ?hi nil] => rewrite (mixed_seg_empty x lo hi)
      | |- context [undef_seg ?x ?lo ?lo] => rewrite (undef_seg_empty x lo)
      | |- context [seg_shape ?x ?lo ?lo] => rewrite (seg_shape_empty x lo)
      | |- context [seg ?x ?lo ?hi (?a :: ?l)] => rewrite (seg_unfold x lo hi l a)
      | |- context [mixed_seg ?x ?lo ?hi (?a :: ?l)] => rewrite (mixed_seg_unfold x lo hi l a)
      | |- context [missing_i ?x ?i ?lo ?hi nil] => rewrite (missing_i_empty x i lo hi)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi nil] => rewrite (mixed_missing_i_empty x i lo hi)
      | |- context [undef_missing_i ?x ?i ?lo ?lo] => rewrite (undef_missing_i_empty x i lo)
      | |- context [missing_i_shape ?x ?i ?lo ?lo] => rewrite (missing_i_shape_empty x i lo)
      | |- context [missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (missing_i_unfold x i lo hi l a)
      | |- context [mixed_missing_i ?x ?i ?lo ?hi (?a :: ?l)] => rewrite (mixed_missing_i_unfold x i lo hi l a)
      | |- context [full ?x ?n nil] => rewrite (full_empty x n)
      | |- context [mixed_full ?x ?n nil] => rewrite (mixed_full_empty x n)
      | |- context [undef_full ?x 0] => rewrite (undef_full_empty x)
      | |- context [full_shape ?x 0] => rewrite (full_shape_empty x)
      | |- context [full ?x ?n (?a :: ?l)] => rewrite (full_unfold x n l a)
      | |- context [mixed_full ?x ?n (?a :: ?l)] => rewrite (mixed_full_unfold x n l a)
      | |- context [undef_full ?x (?n + 1)] => rewrite (undef_full_unfold x n)
      | |- context [full_shape ?x (?n + 1)] => rewrite (full_shape_unfold x n)
    end).

(* Transition Lemmas *)

(* Transition lemma families, grouped by source prefix.
   mixed_at_to_*:
     mixed_at_to_undef_at

   seg_to_*:
     seg_to_mixed_seg
     seg_to_full
     seg_to_undef_seg
     seg_to_seg_shape

   mixed_seg_to_*:
     mixed_seg_to_seg
     mixed_seg_to_mixed_full
     mixed_seg_to_undef_seg
     mixed_seg_to_undef_full

   full_to_*:
     full_to_seg
     full_to_mixed_seg
     full_to_mixed_full
     full_to_undef_full
     full_to_full_shape

   mixed_full_to_*:
     mixed_full_to_mixed_seg
     mixed_full_to_full
     mixed_full_to_undef_seg
     mixed_full_to_undef_full

   undef_seg_to_*:
     undef_seg_to_mixed_seg
     undef_seg_to_undef_full

   undef_full_to_*:
     undef_full_to_undef_seg
     undef_full_to_mixed_seg
     undef_full_to_mixed_full

   seg_shape_to_*:
     seg_shape_to_full_shape
     seg_shape_to_undef_seg

   full_shape_to_*:
     full_shape_to_seg_shape
     full_shape_to_undef_full

   missing_i_to_*:
     missing_i_to_seg_head
     missing_i_to_seg_tail
     missing_i_to_mixed_missing_i
     missing_i_to_undef_missing_i
     missing_i_to_missing_i_shape

   mixed_missing_i_to_*:
     mixed_missing_i_to_mixed_seg_head
     mixed_missing_i_to_mixed_seg_tail
     mixed_missing_i_to_missing_i
     mixed_missing_i_to_undef_missing_i

   undef_missing_i_to_*:
     undef_missing_i_to_undef_seg_head
     undef_missing_i_to_undef_seg_tail
     undef_missing_i_to_mixed_missing_i

   missing_i_shape_to_*:
     missing_i_shape_to_seg_shape_head
     missing_i_shape_to_seg_shape_tail
*)

Lemma full_to_seg : forall x n (l : list A),
  full x n l |-- seg x 0 n l.
Proof.
  intros.
  unfold full, seg.
  unfold indexed_full.
  entailer!.
Qed.

Lemma undef_full_to_undef_seg : forall x n,
  undef_full x n |-- undef_seg x 0 n.
Proof.
  intros.
  unfold undef_full, undef_seg.
  unfold indexed_undef_full.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma full_shape_to_seg_shape : forall x n,
  full_shape x n |-- seg_shape x 0 n.
Proof.
  intros.
  unfold full_shape, seg_shape.
  unfold indexed_undef_full.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma mixed_full_to_mixed_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- mixed_seg x 0 n l.
Proof.
  intros.
  unfold mixed_full, mixed_seg, indexed_full.
  entailer!.
Qed.

Lemma seg_to_mixed_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- mixed_seg x lo hi (map (@Some A) l).
Proof.
  intros.
  revert lo hi; induction l; intros; simpl.
  - rewrite seg_empty.
    rewrite mixed_seg_empty.
    entailer!.
  - rewrite seg_unfold.
    rewrite mixed_seg_unfold.
    simpl mixed_at.
    sep_apply IHl.
    entailer!.
Qed.

Lemma full_to_mixed_seg : forall x n (l : list A),
  full x n l |-- mixed_seg x 0 n (map (@Some A) l).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_mixed_seg.
  entailer!.
Qed.

Lemma mixed_seg_to_seg : forall x lo hi (l : list A),
  mixed_seg x lo hi (map (@Some A) l) |-- seg x lo hi l.
Proof.
  intros.
  revert lo hi; induction l; intros; simpl.
  - rewrite mixed_seg_empty.
    rewrite seg_empty.
    entailer!.
  - rewrite mixed_seg_unfold.
    rewrite seg_unfold.
    simpl mixed_at.
    sep_apply IHl.
    entailer!.
Qed.

Lemma missing_i_to_mixed_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- mixed_missing_i x i lo hi (map (@Some A) l).
Proof.
  intros.
  revert i lo hi; induction l; intros; simpl.
  - rewrite missing_i_empty.
    rewrite mixed_missing_i_empty.
    entailer!.
  - rewrite missing_i_unfold.
    rewrite mixed_missing_i_unfold.
    simpl mixed_at.
    Split; Intros; [Left | Right].
    + sep_apply seg_to_mixed_seg.
      entailer!.
    + sep_apply IHl.
      entailer!.
Qed.

Lemma mixed_missing_i_to_missing_i : forall x i lo hi (l : list A),
  mixed_missing_i x i lo hi (map (@Some A) l) |-- missing_i x i lo hi l.
Proof.
  intros.
  revert i lo hi; induction l; intros; simpl.
  - rewrite mixed_missing_i_empty.
    rewrite missing_i_empty.
    entailer!.
  - rewrite mixed_missing_i_unfold.
    rewrite missing_i_unfold.
    simpl mixed_at.
    Split; Intros; [Left | Right].
    + sep_apply mixed_seg_to_seg.
      entailer!.
    + sep_apply IHl.
      entailer!.
Qed.

Lemma undef_seg_to_mixed_seg : forall x lo hi,
  undef_seg x lo hi |-- mixed_seg x lo hi (repeat None (Z.to_nat (hi - lo))).
Proof.
  intros.
  prop_apply undef_seg_valid. Intros.
  rename H into Hle.
  set (len := Z.to_nat (hi - lo)).
  assert (Hlen: len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert lo hi Hle Hlen.
  induction len; intros.
  - assert (hi = lo) by lia.
    subst hi.
    rewrite undef_seg_empty.
    rewrite mixed_seg_empty.
    entailer!.
  - assert (lo < hi) by lia.
    rewrite (undef_seg_unfold x lo hi) by lia.
    replace (Z.to_nat (hi - lo)) with (S len) by lia.
    simpl.
    rewrite (mixed_seg_unfold x lo hi (repeat None len) None).
    simpl mixed_at.
    sep_apply (IHlen (lo + 1) hi); try lia.
    entailer!.
Qed.

Lemma undef_full_to_mixed_seg : forall x n,
  undef_full x n |-- mixed_seg x 0 n (repeat None (Z.to_nat n)).
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply undef_seg_to_mixed_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (Z.to_nat (n - 0)) with (Z.to_nat n) by lia.
  entailer!.
Qed.

Lemma seg_shift : forall x lo mid hi (l : list A),
  seg x (lo + mid) (lo + hi) l --||-- seg (x + lo * sizeA) mid hi l.
Proof.
  intros.
  revert lo mid hi ; induction l; intros ; ArraySimplify.
  - split ; entailer!.
  - rewrite (at_shift x lo mid a).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHl lo (mid + 1) hi).
    entailer!.
Qed.

Lemma mixed_seg_shift : forall x lo mid hi (l : list (option A)),
  mixed_seg x (lo + mid) (lo + hi) l --||-- mixed_seg (x + lo * sizeA) mid hi l.
Proof.
  intros.
  revert lo mid hi; induction l; intros; ArraySimplify.
  - split; entailer!.
  - rewrite (mixed_at_shift x lo mid a).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHl lo (mid + 1) hi).
    entailer!.
Qed.

Lemma seg_0_shift : forall x lo hi (l : list A),
  seg x lo hi l --||-- seg (x + lo * sizeA) 0 (hi - lo) l.
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite seg_shift.
  entailer!.
Qed.

Lemma mixed_seg_0_shift : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l --||-- mixed_seg (x + lo * sizeA) 0 (hi - lo) l.
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite mixed_seg_shift.
  entailer!.
Qed.

Lemma undef_seg_shift : forall x lo mid hi,
  undef_seg x (lo + mid) (lo + hi) --||-- undef_seg (x + lo * sizeA) mid hi.
Proof.
  intros.
  unfold undef_seg.
  replace (lo + hi - (lo + mid)) with (hi - mid) by lia.
  set (len := Z.to_nat (hi - mid)).
  assert (len = Z.to_nat (hi - mid)) by lia.
  clearbody len.
  revert H. revert lo mid hi ; induction len; intros ; simpl.
  - split ; entailer!.
  - rewrite (undef_at_shift x lo mid).
    replace (mid + lo) with (lo + mid) by lia.
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia.
    rewrite (IHlen lo (mid + 1) hi).
    entailer!.
    lia.
Qed.

Lemma undef_seg_0_shift : forall x lo hi,
  undef_seg x lo hi --||-- undef_seg (x + lo * sizeA) 0 (hi - lo).
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite undef_seg_shift.
  entailer!.
Qed.

Lemma seg_shape_shift : forall x lo mid hi,
  seg_shape x (lo + mid) (lo + hi) --||-- seg_shape (x + lo * sizeA) mid hi.
Proof.
  intros.
  unfold seg_shape.
  replace (lo + hi - (lo + mid)) with (hi - mid) by lia.
  set (len := Z.to_nat (hi - mid)).
  assert (len = Z.to_nat (hi - mid)) by lia.
  clearbody len.
  revert H. revert lo mid hi ; induction len; intros ; simpl.
  - split ; entailer!.
  - split ; Intros a ; Exists a ;
    rewrite (at_shift x lo mid);
    replace (mid + lo) with (lo + mid) by lia;
    replace (lo + mid + 1) with (lo + (mid + 1)) by lia;
    rewrite (IHlen lo (mid + 1) hi);
    entailer!.
Qed.

Lemma seg_shape_0_shift : forall x lo hi,
  seg_shape x lo hi --||-- seg_shape (x + lo * sizeA) 0 (hi - lo).
Proof.
  intros.
  replace lo with (lo + 0) at 1 by lia.
  replace hi with (lo + (hi - lo)) at 1 by lia.
  rewrite seg_shape_shift.
  entailer!.
Qed.

Lemma seg_to_full : forall x lo hi (l : list A),
  seg x lo hi l |-- full (x + lo * sizeA) (hi -
  lo) l.
Proof.
  intros.
  rewrite seg_0_shift.
  unfold seg, full, indexed_full.
  entailer!.
Qed.

Lemma mixed_seg_to_mixed_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- mixed_full (x + lo * sizeA) (hi - lo) l.
Proof.
  intros.
  rewrite mixed_seg_0_shift.
  unfold mixed_seg, mixed_full, indexed_full.
  entailer!.
Qed.

Lemma mixed_full_to_full : forall x n (l : list A),
  mixed_full x n (map (@Some A) l) |-- full x n l.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  entailer!.
Qed.

Lemma full_to_mixed_full : forall x n (l : list A),
  full x n l |-- mixed_full x n (map (@Some A) l).
Proof.
  intros.
  sep_apply full_to_mixed_seg.
  sep_apply (mixed_seg_to_mixed_full x 0 n (map (@Some A) l)).
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_to_mixed_full : forall x n,
  undef_full x n |-- mixed_full x n (repeat None (Z.to_nat n)).
Proof.
  intros.
  sep_apply undef_full_to_mixed_seg.
  sep_apply (mixed_seg_to_mixed_full x 0 n (repeat None (Z.to_nat n))).
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma seg_to_undef_seg : forall x lo hi (l : list A),
  seg x lo hi l |-- undef_seg x lo hi.
Proof.
  intros.
  prop_apply seg_length. Intros.
  revert H ; revert lo; induction l ; intros ; simpl ; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl ; try lia.
    sep_apply cell_to_undef.
    rewrite (undef_seg_unfold x lo hi) ; try lia.
    entailer!.
Qed.

Lemma mixed_seg_to_undef_seg : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_seg x lo hi.
Proof.
  intros.
  prop_apply mixed_seg_length. Intros.
  revert H; revert lo; induction l; intros; simpl; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl; try lia.
    sep_apply mixed_at_to_undef_at.
    rewrite (undef_seg_unfold x lo hi); try lia.
    entailer!.
Qed.

Lemma seg_to_seg_shape : forall x lo hi (l : list A),
  seg x lo hi l |-- seg_shape x lo hi.
Proof.
  intros.
  prop_apply seg_length. Intros.
  revert H ; revert lo; induction l ; intros ; simpl ; ArraySimplify.
  + Intros. subst. ArraySimplify. entailer!.
  + simpl length in H.
    sep_apply IHl ; try lia.
    rewrite (seg_shape_unfold x lo hi) ; try lia.
    Exists a. entailer!.
Qed.

Lemma undef_seg_to_undef_full : forall x lo hi,
  undef_seg x lo hi |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  rewrite undef_seg_0_shift.
  unfold undef_seg, undef_full, indexed_undef_full.
  replace (Z.to_nat (hi - lo - 0)) with (Z.to_nat (hi - lo)) by lia.
  entailer!.
Qed.

Lemma seg_shape_to_full_shape : forall x lo hi,
  seg_shape x lo hi |-- full_shape (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  rewrite seg_shape_0_shift.
  unfold seg_shape, full_shape, indexed_undef_full.
  replace (Z.to_nat (hi - lo - 0)) with (Z.to_nat (hi - lo)) by lia.
  entailer!.
Qed.

Lemma missing_i_to_seg_head : forall x lo hi a (l : list A),
  missing_i x lo lo hi (a :: l) |-- seg x (lo + 1) hi l.
Proof.
  intros.
  rewrite missing_i_unfold.
  Split ; try entailer!.
Qed.

Lemma mixed_missing_i_to_mixed_seg_head : forall x lo hi a (l : list (option A)),
  mixed_missing_i x lo lo hi (a :: l) |-- mixed_seg x (lo + 1) hi l.
Proof.
  intros.
  rewrite mixed_missing_i_unfold.
  Split; try entailer!.
Qed.

Lemma undef_missing_i_to_undef_seg_head : forall x lo hi,
  lo < hi ->
  undef_missing_i x lo lo hi |-- undef_seg x (lo + 1) hi.
Proof.
  intros.
  rewrite undef_missing_i_unfold ; try lia.
  Split ; try entailer!.
Qed.

Lemma missing_i_shape_to_seg_shape_head : forall x lo hi,
  lo < hi ->
  missing_i_shape x lo lo hi |-- seg_shape x (lo + 1) hi.
Proof.
  intros.
  rewrite missing_i_shape_unfold ; try lia.
  Split ; try entailer!.
  Intros x0. entailer!.
Qed.

Lemma missing_i_to_seg_tail : forall x lo hi a (l : list A),
  missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- seg x lo (hi - 1) l.
Proof.
  intros.
  revert lo hi.
  induction l ; simpl ; intros ; ArraySimplify ; Split ; try entailer!.
  prop_apply seg_length. 
  Intros.
  rewrite length_app in H0. simpl in H0. 
  lia.
Qed.

Lemma mixed_missing_i_to_mixed_seg_tail : forall x lo hi a (l : list (option A)),
  mixed_missing_i x (hi - 1) lo hi (l ++ a :: nil) |-- mixed_seg x lo (hi - 1) l.
Proof.
  intros.
  revert lo hi.
  induction l; simpl; intros; ArraySimplify; Split;
    unfold mixed_at, at_, undef_at, index_addr; try entailer!.
  prop_apply mixed_seg_length.
  Intros.
  rewrite length_app in H0. simpl in H0.
  lia.
  sep_apply (IHl (lo + 1) hi). destruct a0; cancel.
Qed.

Lemma undef_missing_i_to_undef_seg_tail : forall x lo hi,
  lo < hi -> 
  undef_missing_i x (hi - 1) lo hi |-- undef_seg x lo (hi - 1).
Proof.
  intros.
  unfold undef_missing_i, undef_seg.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  replace (hi - 1 - lo) with (hi - (lo + 1)) by lia.
  simpl. 
  Split ; try entailer!.
  1: replace (Z.to_nat (hi - (lo + 1))) with O by lia.
  1: simpl; entailer!.
  set (len := Z.to_nat (hi - (lo + 1))).
  assert (len = Z.to_nat (hi - (lo + 1))) by lia.
  clearbody len.
  generalize dependent lo. revert hi.
  induction len ; simpl ; intros ; ArraySimplify.
  - entailer!. 
  - Split ; try entailer!.
    1: replace len with O by lia.
    1: simpl; entailer!.
    sep_apply IHlen ; try lia.
    entailer!. 
Qed.

Lemma missing_i_shape_to_seg_shape_tail : forall x lo hi,
  lo < hi -> 
  missing_i_shape x (hi - 1) lo hi |-- seg_shape x lo (hi - 1).
Proof.
  intros.
  unfold missing_i_shape, seg_shape.
  replace (Z.to_nat (hi - lo)) with (S (Z.to_nat (hi - (lo + 1)))) by lia.
  replace (hi - 1 - lo) with (hi - (lo + 1)) by lia.
  simpl.  
  Split ; try entailer!.
  1: replace (Z.to_nat (hi - (lo + 1))) with O by lia.
  1: simpl; entailer!.
  Intros x0.
  set (len := Z.to_nat (hi - (lo + 1))).
  assert (len = Z.to_nat (hi - (lo + 1))) by lia.
  clearbody len.
  generalize dependent lo. revert hi x0.
  induction len ; simpl ; intros ; ArraySimplify.
  - entailer!.
  - Split ; try entailer!.
    1: replace len with O by lia.
    1: simpl; entailer!.
    1: Exists x0; entailer!.
    Intros x1.
    Exists x0.
    sep_apply IHlen ; try lia.
    entailer!.
Qed.

(* Missing-i transitions: pure, mixed, then shape/undef forgetful variants. *)

Lemma missing_i_to_undef_missing_i : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- undef_missing_i x i lo hi.
Proof.
  intros.
  prop_apply missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l ; simpl ; intros ; ArraySimplify.
  + entailer!.
  + Split ; Intros ; rewrite undef_missing_i_unfold ; try lia ; [Left | Right].
    * sep_apply seg_to_undef_seg.
      entailer!.
    * sep_apply IHl.
      sep_apply cell_to_undef.
      entailer!.
      lia.
Qed.

Lemma mixed_missing_i_to_undef_missing_i : forall x i lo hi (l : list (option A)),
  mixed_missing_i x i lo hi l |-- undef_missing_i x i lo hi.
Proof.
  intros.
  prop_apply mixed_missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l; simpl; intros; ArraySimplify.
  + entailer!.
  + Split; Intros; rewrite undef_missing_i_unfold; try lia; [Left | Right].
    * sep_apply mixed_seg_to_undef_seg.
      entailer!.
    * sep_apply IHl.
      sep_apply mixed_at_to_undef_at.
      entailer!.
      lia.
Qed.

Lemma undef_missing_i_to_mixed_missing_i : forall x i lo hi,
  undef_missing_i x i lo hi |-- mixed_missing_i x i lo hi (repeat None (Z.to_nat (hi - lo))).
Proof.
  intros.
  set (len := Z.to_nat (hi - lo)).
  assert (Hlen: len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert i lo hi Hlen.
  induction len; intros.
  - unfold undef_missing_i, mixed_missing_i.
    rewrite <- Hlen.
    simpl.
    entailer!.
  - assert (lo < hi) by lia.
    rewrite (undef_missing_i_unfold x i lo hi) by lia.
    replace (Z.to_nat (hi - lo)) with (S len) by lia.
    simpl.
     assert (Htail: len = Z.to_nat (hi - (lo + 1))) by lia.
     Split ; Intros.
     1: rewrite (mixed_missing_i_unfold x i lo hi (repeat None len) None);
       simpl mixed_at;
       Left;
       rewrite Htail;
       sep_apply undef_seg_to_mixed_seg;
       entailer!.
     rewrite (mixed_missing_i_unfold x i lo hi (repeat None len) None).
     simpl mixed_at.
     Right.
     sep_apply (IHlen i (lo + 1) hi Htail).
    entailer!.
Qed.

Lemma missing_i_to_missing_i_shape : forall x i lo hi (l : list A),
  missing_i x i lo hi l |-- missing_i_shape x i lo hi.
Proof.
  intros.
  prop_apply missing_i_length. Intros.
  revert H.
  revert i lo hi.
  induction l ; simpl ; intros ; ArraySimplify.
  + entailer!.
  + Split ; Intros ; rewrite missing_i_shape_unfold ; try lia ; [Left | Right].
    * sep_apply seg_to_seg_shape.
      entailer!.
    * sep_apply IHl.
      Exists a.
      entailer!.
      lia.
Qed.

(* Full/segment transitions: preserve information first, then forget to undef/shape. *)

Lemma full_to_undef_full : forall x n (l : list A),
  full x n l |-- undef_full x n.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma mixed_seg_to_undef_full : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  entailer!.
Qed.

Lemma mixed_full_to_undef_seg : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_seg x 0 n.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_undef_seg.
  replace (0 - 0) with 0 by lia.
  replace (x + 0 * sizeA) with x by lia.
  entailer!.
Qed.

Lemma mixed_full_to_undef_full : forall x n (l : list (option A)),
  mixed_full x n l |-- undef_full x n.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma full_to_full_shape : forall x n (l : list A),
  full x n l |-- full_shape x n.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_seg_shape.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma seg_shape_to_seg : forall x lo hi,
  seg_shape x lo hi |-- EX l : list A,
    “ Zlength l = hi - lo ” && seg x lo hi l.
Proof.
  intros x lo hi.
  unfold seg_shape.
  remember (Z.to_nat (hi - lo)) as n eqn:Hn.
  revert lo hi Hn.
  induction n as [|n IH]; intros lo hi Hn.
  - simpl indexed_undef_seg. Intros.
    Exists (@nil A). unfold seg. simpl indexed_seg. entailer!.
    rewrite Zlength_nil. lia.
  - simpl indexed_undef_seg. Intros a.
    sep_apply (IH (lo + 1) hi ltac:(lia)).
    Intros l. Exists (a :: l).
    unfold seg. simpl indexed_seg.
    entailer!. rewrite Zlength_cons. lia.
Qed.

Lemma full_shape_to_full : forall x n,
  full_shape x n |-- EX l : list A,
    “ Zlength l = n ” && full x n l.
Proof.
  intros x n.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_seg. Intros l. Exists l.
  unfold full. entailer!.
Qed.

(* Split & Merge Lemmas  *)

(* Split/merge lemma families, grouped by source prefix.
   seg_split_to_*:
     seg_split_to_missing_i
     seg_split_to_seg

   full_split_to_*:
     full_split_to_missing_i
     full_split_to_seg
     full_split_to_full

   mixed_seg_split_to_*:
     mixed_seg_split_to_mixed_missing_i
     mixed_seg_split_to_undef_missing_i
     mixed_seg_split_to_mixed_seg

   mixed_full_split_to_*:
     mixed_full_split_to_mixed_missing_i
     mixed_full_split_to_undef_missing_i
     mixed_full_split_to_mixed_seg
     mixed_full_split_to_mixed_full

   undef_seg_split_to_*:
     undef_seg_split_to_undef_missing_i
     undef_seg_split_to_undef_seg

   undef_full_split_to_*:
     undef_full_split_to_undef_missing_i
     undef_full_split_to_undef_seg
     undef_full_split_to_undef_full

   seg_shape_split_to_*:
     seg_shape_split_to_missing_i_shape
     seg_shape_split_to_seg_shape

   full_shape_split_to_*:
     full_shape_split_to_missing_i_shape
     full_shape_split_to_seg_shape
     full_shape_split_to_full_shape

   missing_i_merge_to_*:
     missing_i_merge_to_seg
     missing_i_merge_to_full

   mixed_missing_i_merge_to_*:
     mixed_missing_i_merge_to_mixed_seg
     mixed_missing_i_merge_to_mixed_full
     mixed_missing_i_merge_to_undef_seg
     mixed_missing_i_merge_to_undef_full

   undef_missing_i_merge_to_*:
     undef_missing_i_merge_to_undef_seg
     undef_missing_i_merge_to_undef_full

   missing_i_shape_merge_to_*:
     missing_i_shape_merge_to_seg_shape
     missing_i_shape_merge_to_full_shape

   seg_merge_to_*:
     seg_merge_to_seg
     seg_merge_to_full

   mixed_seg_merge_to_*:
     mixed_seg_merge_to_mixed_seg
     mixed_seg_merge_to_mixed_full

   undef_seg_merge_to_*:
     undef_seg_merge_to_undef_seg
     undef_seg_merge_to_undef_full

   seg_shape_merge_to_*:
     seg_shape_merge_to_seg_shape
     seg_shape_merge_to_full_shape

   full_merge_to_*:
     full_merge_to_full

   mixed_full_merge_to_*:
     mixed_full_merge_to_mixed_full

   undef_full_merge_to_*:
     undef_full_merge_to_undef_full

   full_shape_merge_to_*:
     full_shape_merge_to_full_shape
*)

(* Pure and mixed split/merge rules that preserve concrete element information. *)

Lemma seg_split_to_missing_i : forall x lo n m (l : list A) a,
  lo <= n < m ->
  seg x lo m l |-- cell (x + n * sizeA) (Znth (n - lo) l a) ** missing_i x n lo m l.
Proof.
  intros.
  revert H.
  rename m into hi.
  revert lo; induction l; intros; simpl; ArraySimplify.
  + entailer!.
  + pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - Right.
      sep_apply IHl; [ | lia ].
      rewrite Znth_cons by lia.
      replace (n - (lo + 1)) with (n - lo - 1) by lia.
      entailer!.
    - Left.
      subst n.
      replace (lo - lo) with 0 by lia.
      entailer!.
Qed.

Lemma full_split_to_missing_i : forall x n m (l : list A) a,
  0 <= n < m ->
  full x m l |-- cell (x + n * sizeA) (Znth n l a) ** missing_i x n 0 m l.
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (seg_split_to_missing_i x 0 n m l a) ; eauto.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma mixed_seg_split_to_mixed_missing_i : forall x lo n m (l : list (option A)) a,
  lo <= n < m ->
  mixed_seg x lo m l |-- mixed_at x n (Znth (n - lo) l a) ** mixed_missing_i x n lo m l.
Proof.
  intros.
  unfold mixed_seg, mixed_missing_i.
  eapply store_array_rec_split_to_missing_i.
  eauto.
Qed.

Lemma mixed_full_split_to_mixed_missing_i : forall x n m (l : list (option A)) a,
  0 <= n < m ->
  mixed_full x m l |-- mixed_at x n (Znth n l a) ** mixed_missing_i x n 0 m l.
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_seg_split_to_mixed_missing_i x 0 n m l a); eauto.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma missing_i_merge_to_seg: forall x lo n m a (l: list A),
  lo <= n < m ->
  cell (x + n * sizeA) a ** missing_i x n lo m l |-- seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  revert H.
  revert lo n m.
  induction l; intros; simpl ; ArraySimplify ; try entailer!.
  Split ; try entailer!.
  - subst n.
    replace (lo - lo) with 0 by lia.
    simpl.
    entailer!.
  - sep_apply IHl; [ | lia ].
    rewrite replace_Znth_cons by lia.
    replace (n - (lo + 1)) with (n - lo - 1) by lia.
    ArraySimplify.
    entailer!.
Qed.

Lemma missing_i_merge_to_full: forall x n m a (l: list A),
  0 <= n < m ->
  cell (x + n * sizeA) a ** missing_i x n 0 m l |-- full x m (replace_Znth n a l).
Proof.
  intros.
  sep_apply (missing_i_merge_to_seg x 0 n m a l) ; eauto.
  sep_apply seg_to_full.
  replace (n - 0) with n by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_mixed_seg: forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- mixed_seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros.
  unfold mixed_seg, mixed_missing_i.
  eapply store_array_missing_i_merge_to_rec.
  eauto.
Qed.

Lemma mixed_missing_i_merge_to_mixed_full: forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- mixed_full x m (replace_Znth n a l).
Proof.
  intros.
  sep_apply (mixed_missing_i_merge_to_mixed_seg x 0 n m a l); eauto.
  sep_apply mixed_seg_to_mixed_full.
  replace (n - 0) with n by lia.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  undef_seg x lo m |-- undef_cell (x + n * sizeA) ** undef_missing_i x n lo m.
Proof.
  intros.
  unfold undef_seg, undef_missing_i.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi; induction len; intros; simpl.
  + entailer!.
  + pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - Right. entailer!.
      sep_apply (IHlen (lo + 1) n hi) ; eauto ; try lia.
      entailer!.
    - Left.
      subst n. entailer!.
Qed.

Lemma undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  undef_full x m |-- undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_missing_i x 0 n m) ; eauto.
  entailer!.
Qed.

Lemma undef_missing_i_merge_to_undef_seg: forall x lo n m,
  lo <= n < m ->
  undef_cell (x + n * sizeA) ** undef_missing_i x n lo m |-- undef_seg x lo m.
Proof.
  intros.
  unfold undef_seg, undef_missing_i.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi.
  induction len; intros; simpl ; try entailer!.
  Split ; try entailer!.
  - subst n.
    replace (lo - lo) with 0 by lia.
    simpl.
    entailer!.
  - sep_apply (IHlen (lo + 1) n hi) ; try lia.
    entailer!.
Qed.

Lemma undef_missing_i_merge_to_undef_full: forall x n m,
  0 <= n < m ->
  undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m |-- undef_full x m.
Proof.
  intros.
  sep_apply (undef_missing_i_merge_to_undef_seg x 0 n m) ; eauto.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

(* Forgetful mixed split/merge rules that drop element values to undef arrays. *)

Lemma mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option A)),
  lo <= n < m ->
  mixed_seg x lo m l |-- undef_cell (x + n * sizeA) ** undef_missing_i x n lo m.
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_missing_i x lo n m); eauto.
  entailer!.
Qed.

Lemma mixed_full_split_to_undef_missing_i : forall x n m (l : list (option A)),
  0 <= n < m ->
  mixed_full x m l |-- undef_cell (x + n * sizeA) ** undef_missing_i x n 0 m.
Proof.
  intros.
  sep_apply mixed_full_to_undef_full.
  sep_apply (undef_full_split_to_undef_missing_i x n m); eauto.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_undef_seg: forall x lo n m a (l: list (option A)),
  lo <= n < m ->
  mixed_at x n a ** mixed_missing_i x n lo m l |-- undef_seg x lo m.
Proof.
  intros.
  sep_apply mixed_at_to_undef_at.
  sep_apply mixed_missing_i_to_undef_missing_i.
  sep_apply (undef_missing_i_merge_to_undef_seg x lo n m); eauto.
  entailer!.
Qed.

Lemma mixed_missing_i_merge_to_undef_full: forall x n m a (l: list (option A)),
  0 <= n < m ->
  mixed_at x n a ** mixed_missing_i x n 0 m l |-- undef_full x m.
Proof.
  intros.
  sep_apply (mixed_missing_i_merge_to_undef_seg x 0 n m a l); eauto.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  seg_shape x lo m |-- EX a, cell (x + n * sizeA) a ** missing_i_shape x n lo m.
Proof.
  intros.
  unfold seg_shape, missing_i_shape.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi; induction len; intros; simpl.
  + entailer!.
  + Intros a.
    pose proof Z_le_lt_eq_dec lo n ltac:(lia) as [? | ?].
    - sep_apply (IHlen (lo + 1) n hi) ; eauto ; try lia.
      Intros a0. Exists a0.
      Right. entailer!. Exists a.
      entailer!.
    - Exists a. Left.
      subst n.
       entailer!.
Qed.

Lemma full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  full_shape x m |-- EX a, cell (x + n * sizeA) a ** missing_i_shape x n 0 m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (seg_shape_split_to_missing_i_shape x 0 n m) ; eauto.
  entailer!.
Qed.

Lemma missing_i_shape_merge_to_seg_shape: forall x lo n m a,
  lo <= n < m ->
  cell (x + n * sizeA) a ** missing_i_shape x n lo m |-- seg_shape x lo m.
Proof.
  intros.
  unfold seg_shape, missing_i_shape.
  revert H.
  rename m into hi.
  set (len := Z.to_nat (hi - lo)).
  assert (len = Z.to_nat (hi - lo)) by lia.
  clearbody len.
  revert H.
  revert lo n hi.
  induction len; intros; simpl ; try entailer!.
  Split ; try entailer!.
  - subst n. Exists a. entailer!.
  - Intros x0.
    sep_apply (IHlen (lo + 1) n hi) ; try lia.
    Exists x0.
    entailer!.
Qed.

Lemma missing_i_shape_merge_to_full_shape: forall x n m a,
  0 <= n < m ->
  cell (x + n * sizeA) a ** missing_i_shape x n 0 m |-- full_shape x m.
Proof.
  intros.
  sep_apply (missing_i_shape_merge_to_seg_shape x 0 n m) ; eauto.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_split_to_seg : forall x lo mid hi (l : list A),
  lo <= mid <= hi ->
  seg x lo hi l |-- seg x lo mid (sublist 0 (mid - lo) l) ** seg x mid hi (sublist (mid - lo) (hi - lo) l).
Proof.
  intros.
  generalize dependent lo. revert mid hi.
  induction l; intros ; ArraySimplify.
  - do 2 rewrite Zsublist_of_nil.
    ArraySimplify.
    entailer!.
  - prop_apply seg_length. Intros.
    destruct (Z_lt_ge_dec mid (lo + 1)).
    + assert (mid = lo) by lia; subst mid.
      rewrite Zsublist_nil by lia.
      replace (lo - lo) with 0 by lia.
      rewrite sublist_cons1 ; try lia.
      ArraySimplify.
      rewrite sublist_self.
      entailer!.
      rewrite Zlength_correct. lia.
    + rewrite sublist_cons1 by lia.
      rewrite sublist_cons2; try lia.
      2 :{
        rewrite Zlength_correct. simpl. lia.
      }
      replace (mid - lo - 1) with (mid - (lo + 1)) by lia.
      replace (hi - lo - 1) with (hi - (lo + 1)) by lia.
      sep_apply (IHl mid) ; try lia.
      ArraySimplify.
      entailer!.
Qed.

Lemma undef_seg_split_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo hi |-- undef_seg x lo mid ** undef_seg x mid hi.
Proof.
  intros.
  unfold undef_seg.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - assert (mid = lo) by lia.
    subst.
    entailer!.
  - apply IHlen1; lia.
Qed.

Lemma seg_shape_split_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo hi |-- seg_shape x lo mid ** seg_shape x mid hi.
Proof.
  intros.
  unfold seg_shape.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - assert (mid = lo) by lia.
    subst.
    entailer!.
  - Intros x0. Exists x0.
    sep_apply IHlen1 ; eauto ; try lia.
    entailer!.
Qed.

Lemma mixed_seg_split_to_mixed_seg : forall x lo mid hi (l : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo hi l |--
  mixed_seg x lo mid (sublist 0 (mid - lo) l) ** mixed_seg x mid hi (sublist (mid - lo) (hi - lo) l).
Proof.
  intros.
  generalize dependent lo. revert mid hi.
  induction l; intros; ArraySimplify.
  - do 2 rewrite Zsublist_of_nil.
    ArraySimplify.
    entailer!.
  - prop_apply mixed_seg_length. Intros.
    destruct (Z_lt_ge_dec mid (lo + 1)).
    + assert (mid = lo) by lia; subst mid.
      rewrite Zsublist_nil by lia.
      replace (lo - lo) with 0 by lia.
      rewrite sublist_cons1; try lia.
      ArraySimplify.
      rewrite sublist_self.
      entailer!.
      rewrite Zlength_correct. lia.
    + rewrite sublist_cons1 by lia.
      rewrite sublist_cons2; try lia.
      2 : {
        rewrite Zlength_correct. simpl. lia.
      }
      replace (mid - lo - 1) with (mid - (lo + 1)) by lia.
      replace (hi - lo - 1) with (hi - (lo + 1)) by lia.
      sep_apply (IHl mid); try lia.
      ArraySimplify.
      entailer!.
Qed.

Lemma full_split_to_seg : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  seg x 0 n (sublist 0 n l) ** seg x n m (sublist n m l).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (seg_split_to_seg x 0 n m l) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma mixed_full_split_to_mixed_seg : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_seg x 0 n (sublist 0 n l) ** mixed_seg x n m (sublist n m l).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_seg_split_to_mixed_seg x 0 n m l); try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_split_to_full : forall x n m (l : list A),
  0 <= n <= m ->
  full x m l |--
  full x n (sublist 0 n l) ** full (x + n * sizeA) (m - n) (sublist n m l).
Proof.
  intros.
  sep_apply full_split_to_seg ; eauto.
  sep_apply seg_to_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply seg_to_full.
Qed.

Lemma mixed_full_split_to_mixed_full : forall x n m (l : list (option A)),
  0 <= n <= m ->
  mixed_full x m l |--
  mixed_full x n (sublist 0 n l) ** mixed_full (x + n * sizeA) (m - n) (sublist n m l).
Proof.
  intros.
  sep_apply mixed_full_split_to_mixed_seg; eauto.
  sep_apply mixed_seg_to_mixed_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply mixed_seg_to_mixed_full.
Qed.

Lemma undef_full_split_to_undef_seg : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_seg x 0 n ** undef_seg x n m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_seg_split_to_undef_seg x 0 n m) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_full_split_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x m |--
  undef_full x n ** undef_full (x + n * sizeA) (m - n).
Proof.
  intros.
  sep_apply undef_full_split_to_undef_seg ; eauto.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply undef_seg_to_undef_full.
Qed.

Lemma full_shape_split_to_seg_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  seg_shape x 0 n ** seg_shape x n m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (seg_shape_split_to_seg_shape x 0 n m) ; try lia.
  replace (n - 0) with n by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_shape_split_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x m |--
  full_shape x n ** full_shape (x + n * sizeA) (m - n).
Proof.
  intros.
  sep_apply full_shape_split_to_seg_shape ; eauto.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
  apply seg_shape_to_full_shape.
Qed.

Lemma seg_merge_to_seg : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- seg x lo hi (l1 ++ l2).
Proof.
  intros.
  generalize dependent lo. revert mid hi l2.
  induction l1; intros ; ArraySimplify.
  - rewrite app_nil_l.
    Intros. subst.
    entailer!.
  - simpl. ArraySimplify.
    entailer!.
    prop_apply seg_length. Intros.
    apply IHl1. lia.
Qed.

Lemma mixed_seg_merge_to_mixed_seg : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_seg x lo hi (l1 ++ l2).
Proof.
  intros.
  generalize dependent lo. revert mid hi l2.
  induction l1; intros; ArraySimplify.
  - rewrite app_nil_l.
    Intros. subst.
    entailer!.
  - simpl. ArraySimplify.
    entailer!.
    prop_apply mixed_seg_length. Intros.
    apply IHl1. lia.
Qed.

Lemma undef_seg_merge_to_undef_seg : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_seg x lo hi.
Proof.
  intros.
   unfold undef_seg.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - subst.
    entailer!.
  - apply IHlen1; lia.
Qed.

Lemma seg_shape_merge_to_seg_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- seg_shape x lo hi.
Proof.
  intros.
  unfold seg_shape.
  set (len1 := Z.to_nat (mid - lo)).
  set (len2 := Z.to_nat (hi - mid)).
  replace (Z.to_nat (hi - lo)) with (len1 + len2)%nat by lia.
  assert (len1 = Z.to_nat (mid - lo)) by lia.
  assert (len2 = Z.to_nat (hi - mid)) by lia.
  clearbody len1. clearbody len2.
  generalize dependent mid. revert lo hi len2.
  induction len1; intros ; simpl ; try entailer!.
  - subst.
    entailer!.
  - Intros x0. Exists x0.
    sep_apply IHlen1 ; eauto ; try lia.
    entailer!.
Qed.

Lemma seg_merge_to_full : forall x lo mid hi (l1 l2 : list A),
  lo <= mid <= hi ->
  seg x lo mid l1 ** seg x mid hi l2 |-- full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
Proof.
  intros.
  sep_apply seg_merge_to_seg ; eauto.
  sep_apply seg_to_full.
  entailer!.
Qed.

Lemma mixed_seg_merge_to_mixed_full : forall x lo mid hi (l1 l2 : list (option A)),
  lo <= mid <= hi ->
  mixed_seg x lo mid l1 ** mixed_seg x mid hi l2 |-- mixed_full (x + lo * sizeA) (hi - lo) (l1 ++ l2).
Proof.
  intros.
  sep_apply mixed_seg_merge_to_mixed_seg; eauto.
  sep_apply mixed_seg_to_mixed_full.
  entailer!.
Qed.

Lemma full_merge_to_full : forall x n m (l1 l2 : list A),
  0 <= n <= m ->
  full x n l1 ** full (x + n * sizeA) (m - n) l2 |-- full x m (l1 ++ l2).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply (full_to_seg (x + n * sizeA)).
  rewrite <- seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (seg_merge_to_full x 0 n m) ; eauto.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma full_snoc : forall x n (l : list A) a,
  0 <= n -> Zlength l = n ->
  full x n l ** cell (x + n * sizeA) a |-- full x (n + 1) (l ++ a :: nil).
Proof.
  intros x n l a Hn Hlen.
  eapply derivable1_trans with
    (y := full x n l ** full (x + n * sizeA) 1 [a]).
  - rewrite full_unfold, seg_empty. entailer!.
  - pose proof (full_merge_to_full x n (n + 1) l [a] ltac:(lia)) as Hmerge.
    replace (n + 1 - n) with 1 in Hmerge by lia.
    exact Hmerge.
Qed.

Lemma missing_i_replace_same : forall x i lo hi (l : list A) a,
  lo <= i < hi -> Zlength l = hi - lo ->
  missing_i x i lo hi l |--
  missing_i x i lo hi (replace_Znth (i - lo) a l).
Proof.
  intros x i lo hi l a.
  revert i lo hi.
  induction l as [|v l IH]; intros i lo hi Hi Hlen.
  - rewrite Zlength_nil in Hlen. lia.
  - rewrite missing_i_unfold. Split; Intros.
    + subst i. replace (lo - lo) with 0 by lia.
      change (seg x (lo + 1) hi l |-- missing_i x lo lo hi (a :: l)).
      rewrite missing_i_unfold. Left. entailer!.
    + rewrite replace_Znth_cons by lia.
      rewrite missing_i_unfold. Right.
      replace (i - lo - 1) with (i - (lo + 1)) by lia.
      sep_apply (IH i (lo + 1) hi ltac:(lia)
        ltac:(rewrite Zlength_cons in Hlen; lia)).
      entailer!.
Qed.

Lemma mixed_full_merge_to_mixed_full : forall x n m (l1 l2 : list (option A)),
  0 <= n <= m ->
  mixed_full x n l1 ** mixed_full (x + n * sizeA) (m - n) l2 |-- mixed_full x m (l1 ++ l2).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply (mixed_full_to_mixed_seg (x + n * sizeA)).
  rewrite <- mixed_seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (mixed_seg_merge_to_mixed_full x 0 n m); eauto.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma undef_seg_merge_to_undef_full : forall x lo mid hi,
  lo <= mid <= hi ->
  undef_seg x lo mid ** undef_seg x mid hi |-- undef_full (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply undef_seg_merge_to_undef_seg ; eauto.
  sep_apply undef_seg_to_undef_full.
  entailer!.
Qed.

Lemma undef_full_merge_to_undef_full : forall x n m,
  0 <= n <= m ->
  undef_full x n ** undef_full (x + n * sizeA) (m - n) |-- undef_full x m.
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply (undef_full_to_undef_seg (x + n * sizeA)).
  rewrite <- undef_seg_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (undef_seg_merge_to_undef_seg x 0 n m) ; eauto.
  replace (Z.to_nat n + Z.to_nat (m - n))%nat with (Z.to_nat m) by lia.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_merge_to_full_shape : forall x lo mid hi,
  lo <= mid <= hi ->
  seg_shape x lo mid ** seg_shape x mid hi |-- full_shape (x + lo * sizeA) (hi - lo).
Proof.
  intros.
  sep_apply seg_shape_merge_to_seg_shape ; eauto.
  sep_apply seg_shape_to_full_shape.
  entailer!.
Qed.

Lemma full_shape_merge_to_full_shape : forall x n m,
  0 <= n <= m ->
  full_shape x n ** full_shape (x + n * sizeA) (m - n) |-- full_shape x m.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply (full_shape_to_seg_shape (x + n * sizeA)).
  rewrite <- seg_shape_shift.
  replace (n + 0) with n by lia.
  replace (n + (m - n)) with m by lia.
  sep_apply (seg_shape_merge_to_seg_shape x 0 n m) ; eauto.
  replace (Z.to_nat n + Z.to_nat (m - n))%nat with (Z.to_nat m) by lia.
  sep_apply seg_shape_to_full_shape.
  replace (x + 0 * sizeA) with x by lia.
  replace (m - 0) with m by lia.
  entailer!.
Qed.

Lemma seg_shape_to_undef_seg : forall x lo hi,
  seg_shape x lo hi |-- undef_seg x lo hi.
Proof.
  intros.
  unfold seg_shape , undef_seg.
  set (len := Z.to_nat (hi - lo)).
  clearbody len.
  revert lo hi.
  induction len ; simpl ; intros ; ArraySimplify ; try entailer!.
  Intros x0.
  unfold at_, undef_at.
  sep_apply cell_to_undef.
  entailer!.
Qed.

Lemma full_shape_to_undef_full : forall x n,
  full_shape x n |-- undef_full x n.
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_undef_seg.
  sep_apply undef_seg_to_undef_full.
  replace (x + 0 * sizeA) with x by lia.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

(** Predicate to align *)

Lemma undef_seg_to_align : forall x lo hi,
  undef_seg x lo hi |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  unfold undef_seg.
  set (n := Z.to_nat (hi - lo)).
  assert (n = Z.to_nat (hi - lo)) by lia.
  clearbody n.
  generalize dependent lo. revert hi.
  induction n; intros; simpl; try entailer!.
  - replace ((hi - lo) * sizeA) with 0 by lia.
    unfold store_align_n. Exists nil.
    simpl. entailer!. constructor.
  - sep_apply IHn ; try lia.
    sep_apply undef_cell_to_align.
    sep_apply (store_align_merge sizeA ((hi - (lo + 1)) * sizeA)).
    replace (sizeA + (hi - (lo + 1)) * sizeA) with ((hi - lo) * sizeA) by lia.
    entailer!.
Qed.

Lemma seg_to_align : forall x lo hi (l : list A),
  seg x lo hi l |-- store_align_n ((hi - lo) * sizeA) .
Proof.
  intros.
  sep_apply seg_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma mixed_seg_to_align : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  sep_apply mixed_seg_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma seg_shape_to_align : forall x lo hi,
  seg_shape x lo hi |-- store_align_n ((hi - lo) * sizeA).
Proof.
  intros.
  sep_apply seg_shape_to_undef_seg.
  sep_apply undef_seg_to_align.
  entailer!.
Qed.

Lemma full_to_align : forall x n (l : list A),
  full x n l |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply full_to_seg.
  sep_apply seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma mixed_full_to_align : forall x n (l : list (option A)),
  mixed_full x n l |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply mixed_full_to_mixed_seg.
  sep_apply mixed_seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_to_align : forall x n,
  undef_full x n |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply undef_full_to_undef_seg.
  sep_apply undef_seg_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma full_shape_to_align : forall x n,
  full_shape x n |-- store_align_n (n * sizeA).
Proof.
  intros.
  sep_apply full_shape_to_seg_shape.
  sep_apply seg_shape_to_align.
  replace (n - 0) with n by lia.
  entailer!.
Qed.

Lemma undef_full_valid : forall x n,
  undef_full x n |-- “ 0 <= n ”.
Proof.
  intros.
  unfold undef_full, indexed_undef_full.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - entailer!.
  - replace (Z.to_nat n) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

Lemma full_shape_valid : forall x n,
  full_shape x n |-- “ 0 <= n ”.
Proof.
  intros.
  unfold full_shape, indexed_undef_full.
  destruct (Z_le_gt_dec 0 n) as [H | H].
  - entailer!.
  - replace (Z.to_nat n) with 0%nat by lia.
    simpl.
    entailer!.
Qed.

(** Predicate byte-length range with the address-space-sized upper bound *)

Lemma seg_length_range : forall x lo hi (l : list A),
  seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma mixed_seg_length_range : forall x lo hi (l : list (option A)),
  mixed_seg x lo hi l |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply mixed_seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma undef_seg_length_range : forall x lo hi,
  undef_seg x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply undef_seg_to_align.
  - apply store_align_n_range.
Qed.

Lemma seg_shape_length_range : forall x lo hi,
  seg_shape x lo hi |-- “ 0 <= (hi - lo) * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply seg_shape_to_align.
  - apply store_align_n_range.
Qed.

Lemma full_length_range : forall x n (l : list A),
  full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply full_to_align.
  - apply store_align_n_range.
Qed.

Lemma mixed_full_length_range : forall x n (l : list (option A)),
  mixed_full x n l |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply mixed_full_to_align.
  - apply store_align_n_range.
Qed.

Lemma undef_full_length_range : forall x n,
  undef_full x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply undef_full_to_align.
  - apply store_align_n_range.
Qed.

Lemma full_shape_length_range : forall x n,
  full_shape x n |-- “ 0 <= n * sizeA <= addr_max_unsigned + 1 ”.
Proof.
  intros.
  eapply derivable1_trans.
  - apply full_shape_to_align.
  - apply store_align_n_range.
Qed.
(* END GENERIC ARRAY CANONICAL BODY *)

End Cells.
End GenericArrayLib.

Definition repeat_Z {A: Type} (a: A) (n: Z): list A :=
  repeat a (Z.to_nat n).

Lemma repeat_Z_tail : forall {A: Type} (a: A) n,
  n >= 0 ->
  repeat_Z a (n + 1) = repeat_Z a n ++ a :: nil.
Proof.
  intros.
  unfold repeat_Z.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  set (Z.to_nat n) as m.
  clearbody m. clear H n. 
  rename m into n. 
  induction n ; simpl in *; auto. 
  rewrite IHn. auto. 
Qed.

Definition SingleSome {A : Type} (l : list (option A)) (n : Z) (a : A) : Prop :=
  Znth n l None = Some a /\ forall m, (0 <= m < Zlength l -> m <> n -> Znth m l None = None).

End ArrayLibCoreSig.
