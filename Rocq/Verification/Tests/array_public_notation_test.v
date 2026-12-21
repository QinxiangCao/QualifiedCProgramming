(** Structural array lemmas applied to ordinary scalar-store notation. *)
From Coq Require Import ZArith.
From SimpleC.SL Require Import SeparationLogic.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac_scope.

(* A program layout must not change the pointer stride of a library lemma.
   The row and its slot are deliberately not adjacent in the premise. *)
Section PointerRow.
  Context {layout : CEnv}.

  Lemma notation_ptr_row_split : forall p i n rows,
    0 <= i < n ->
    IntPtrArray2.full p n rows |-- EX q,
      ((p + i * ptr_size_Z) # Ptr |-> q) **
      IntPtrArray2.ElemArray.full q (Zlength (Znth i rows nil)) (Znth i rows nil) **
      IntPtrArray2.missing_i p n i q rows.
  Proof.
    intros p i n rows Hi.
    sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i p i n rows Hi).
    Intros q. Exists q.
    cancel ((p + i * sizeof(PTR)) # Ptr |-> q). cancel.
  Qed.

  Lemma notation_ptr_row_merge : forall p i n q rows row,
    0 <= i < n ->
    IntPtrArray2.ElemArray.full q (Zlength row) row **
    (IntPtrArray2.missing_i p n i q rows ** ((p + i * sizeof(PTR)) # Ptr |-> q))
      |-- IntPtrArray2.full p n (replace_Znth i row rows).
  Proof.
    intros p i n q rows row Hi.
    sep_apply_l_atomic (IntPtrArray2.missing_i_merge_to_full p i n q rows row Hi).
    cancel.
  Qed.
End PointerRow.

Lemma notation_mixed_at_to_undef_at : forall x lo a,
  IntArray.mixed_at x lo a |-- (x + lo * sizeof(INT)) # Int |->_.
Proof.
  intros x lo a.
  sep_apply (IntArray.mixed_at_to_undef_at x lo a). cancel.
Qed.

Lemma notation_seg_single : forall x lo a, 
  (x + lo * sizeof(INT)) # Int |-> a |-- IntArray.seg x lo (lo + 1) (a :: nil).
Proof.
  intros x lo a.
  sep_apply (IntArray.seg_single x lo a). cancel.
Qed.

Lemma notation_undef_seg_single: forall x lo,
  (x + lo * sizeof(INT)) # Int |->_ |-- IntArray.undef_seg x lo (lo + 1).
Proof.
  intros x lo.
  sep_apply (IntArray.undef_seg_single x lo). cancel.
Qed.

Lemma notation_seg_shape_single : forall x lo a,
  (x + lo * sizeof(INT)) # Int |-> a |-- IntArray.seg_shape x lo (lo + 1).
Proof.
  intros x lo a.
  sep_apply (IntArray.seg_shape_single x lo a). cancel.
Qed.

Lemma notation_seg_unfold : forall x lo hi (l : list Z) a,
  IntArray.seg x lo hi (a :: l) --||-- (x + lo * sizeof(INT)) # Int |-> a ** IntArray.seg x (lo + 1) hi l.
Proof.
  intros x lo hi l a.
  split.
  - sep_apply (proj1 (IntArray.seg_unfold x lo hi l a)). cancel.
  - sep_apply (proj2 (IntArray.seg_unfold x lo hi l a)). cancel.
Qed.

Lemma notation_undef_seg_unfold : forall x lo hi,
  lo < hi ->
  IntArray.undef_seg x lo hi --||-- (x + lo * sizeof(INT)) # Int |->_ ** IntArray.undef_seg x (lo + 1) hi.
Proof.
  intros x lo hi H.
  split.
  - sep_apply (proj1 (IntArray.undef_seg_unfold x lo hi H)). cancel.
  - sep_apply (proj2 (IntArray.undef_seg_unfold x lo hi H)). cancel.
Qed.

Lemma notation_seg_shape_unfold : forall x lo hi,
  lo < hi ->
  IntArray.seg_shape x lo hi --||-- EX a, (x + lo * sizeof(INT)) # Int |-> a ** IntArray.seg_shape x (lo + 1) hi.
Proof.
  intros x lo hi H.
  split.
  - sep_apply (proj1 (IntArray.seg_shape_unfold x lo hi H)). cancel.
  - sep_apply (proj2 (IntArray.seg_shape_unfold x lo hi H)). cancel.
Qed.

Lemma notation_missing_i_unfold : forall x i lo hi (l : list Z) a,
  IntArray.missing_i x i lo hi (a :: l) --||--
   “ i = lo ” && IntArray.seg x (lo + 1) hi l || 
   “ i > lo ” && (x + lo * sizeof(INT)) # Int |-> a ** IntArray.missing_i x i (lo + 1) hi l.
Proof.
  intros x i lo hi l a.
  split.
  - sep_apply (proj1 (IntArray.missing_i_unfold x i lo hi l a)). cancel.
  - sep_apply (proj2 (IntArray.missing_i_unfold x i lo hi l a)). cancel.
Qed.

Lemma notation_undef_missing_i_unfold : forall x i lo hi,
  lo < hi ->
  IntArray.undef_missing_i x i lo hi --||--
   “ i = lo ” && IntArray.undef_seg x (lo + 1) hi || 
   “ i > lo ” && (x + lo * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x i (lo + 1) hi.
Proof.
  intros x i lo hi H.
  split.
  - sep_apply (proj1 (IntArray.undef_missing_i_unfold x i lo hi H)). cancel.
  - sep_apply (proj2 (IntArray.undef_missing_i_unfold x i lo hi H)). cancel.
Qed.

Lemma notation_missing_i_shape_unfold : forall x i lo hi,
  lo < hi ->
  IntArray.missing_i_shape x i lo hi --||--
   “ i = lo ” && IntArray.seg_shape x (lo + 1) hi || 
   “ i > lo ” && (EX a, (x + lo * sizeof(INT)) # Int |-> a) ** IntArray.missing_i_shape x i (lo + 1) hi.
Proof. intros. rewrite IntArray.missing_i_shape_unfold by assumption. reflexivity. Qed.

Lemma notation_full_unfold : forall x n (l : list Z) a,
  IntArray.full x n (a :: l) --||-- x # Int |-> a ** IntArray.seg x 1 n l.
Proof.
  intros x n l a.
  split.
  - sep_apply (proj1 (IntArray.full_unfold x n l a)). cancel.
  - sep_apply (proj2 (IntArray.full_unfold x n l a)). cancel.
Qed.

Lemma notation_undef_full_unfold : forall x n (l : list Z),
  n >= 0 -> 
  IntArray.undef_full x (n + 1) --||-- x # Int |->_ ** IntArray.undef_seg x 1 (n + 1).
Proof.
  intros x n l H.
  split.
  - sep_apply (proj1 (IntArray.undef_full_unfold x n l H)). cancel.
  - sep_apply (proj2 (IntArray.undef_full_unfold x n l H)). cancel.
Qed.

Lemma notation_full_shape_unfold : forall x n (l : list Z),
  n >= 0 -> 
  IntArray.full_shape x (n + 1) --||-- EX a, x # Int |-> a ** IntArray.seg_shape x 1 (n + 1).
Proof.
  intros x n l H.
  split.
  - sep_apply (proj1 (IntArray.full_shape_unfold x n l H)). cancel.
  - sep_apply (proj2 (IntArray.full_shape_unfold x n l H)). cancel.
Qed.

Lemma notation_seg_split_to_missing_i : forall x lo n m (l : list Z) a,
  lo <= n < m ->
  IntArray.seg x lo m l |-- (x + n * sizeof(INT)) # Int |-> (Znth (n - lo) l a) ** IntArray.missing_i x n lo m l.
Proof.
  intros x lo n m l a H.
  sep_apply (IntArray.seg_split_to_missing_i x lo n m l a H). cancel.
Qed.

Lemma notation_full_split_to_missing_i : forall x n m (l : list Z) a,
  0 <= n < m ->
  IntArray.full x m l |-- (x + n * sizeof(INT)) # Int |-> (Znth n l a) ** IntArray.missing_i x n 0 m l.
Proof.
  intros x n m l a H.
  sep_apply (IntArray.full_split_to_missing_i x n m l a H). cancel.
Qed.

Lemma notation_missing_i_merge_to_seg: forall x lo n m a (l: list Z),
  lo <= n < m -> 
  (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i x n lo m l |-- IntArray.seg x lo m (replace_Znth (n - lo) a l).
Proof.
  intros x lo n m a l H.
  sep_apply (IntArray.missing_i_merge_to_seg x lo n m a l H). cancel.
Qed.

Lemma notation_missing_i_merge_to_full: forall x n m a (l: list Z),
  0 <= n < m -> 
  (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i x n 0 m l |-- IntArray.full x m (replace_Znth n a l).
Proof.
  intros x n m a l H.
  sep_apply (IntArray.missing_i_merge_to_full x n m a l H). cancel.
Qed.

Lemma notation_undef_seg_split_to_undef_missing_i : forall x lo n m,
  lo <= n < m ->
  IntArray.undef_seg x lo m |-- (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n lo m.
Proof.
  intros x lo n m H.
  sep_apply (IntArray.undef_seg_split_to_undef_missing_i x lo n m H). cancel.
Qed.

Lemma notation_undef_full_split_to_undef_missing_i : forall x n m,
  0 <= n < m ->
  IntArray.undef_full x m |-- (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n 0 m.
Proof.
  intros x n m H.
  sep_apply (IntArray.undef_full_split_to_undef_missing_i x n m H). cancel.
Qed.

Lemma notation_undef_missing_i_merge_to_undef_seg: forall x lo n m,
  lo <= n < m -> 
  (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n lo m |-- IntArray.undef_seg x lo m.
Proof.
  intros x lo n m H.
  sep_apply (IntArray.undef_missing_i_merge_to_undef_seg x lo n m H). cancel.
Qed.

Lemma notation_undef_missing_i_merge_to_undef_full: forall x n m,
  0 <= n < m -> 
  (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n 0 m |-- IntArray.undef_full x m.
Proof.
  intros x n m H.
  sep_apply (IntArray.undef_missing_i_merge_to_undef_full x n m H). cancel.
Qed.

Lemma notation_mixed_seg_split_to_undef_missing_i : forall x lo n m (l : list (option Z)),
  lo <= n < m ->
  IntArray.mixed_seg x lo m l |-- (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n lo m.
Proof.
  intros x lo n m l H.
  sep_apply (IntArray.mixed_seg_split_to_undef_missing_i x lo n m l H). cancel.
Qed.

Lemma notation_mixed_full_split_to_undef_missing_i : forall x n m (l : list (option Z)),
  0 <= n < m ->
  IntArray.mixed_full x m l |-- (x + n * sizeof(INT)) # Int |->_ ** IntArray.undef_missing_i x n 0 m.
Proof.
  intros x n m l H.
  sep_apply (IntArray.mixed_full_split_to_undef_missing_i x n m l H). cancel.
Qed.

Lemma notation_seg_shape_split_to_missing_i_shape : forall x lo n m,
  lo <= n < m ->
  IntArray.seg_shape x lo m |-- EX a, (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i_shape x n lo m.
Proof.
  intros x lo n m H.
  sep_apply (IntArray.seg_shape_split_to_missing_i_shape x lo n m H). cancel.
Qed.

Lemma notation_full_shape_split_to_missing_i_shape : forall x n m,
  0 <= n < m ->
  IntArray.full_shape x m |-- EX a, (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i_shape x n 0 m.
Proof.
  intros x n m H.
  sep_apply (IntArray.full_shape_split_to_missing_i_shape x n m H). cancel.
Qed.

Lemma notation_missing_i_shape_merge_to_seg_shape: forall x lo n m a,
  lo <= n < m -> 
  (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i_shape x n lo m |-- IntArray.seg_shape x lo m.
Proof.
  intros x lo n m a H.
  sep_apply (IntArray.missing_i_shape_merge_to_seg_shape x lo n m a H). cancel.
Qed.

Lemma notation_missing_i_shape_merge_to_full_shape: forall x n m a,
  0 <= n < m -> 
  (x + n * sizeof(INT)) # Int |-> a ** IntArray.missing_i_shape x n 0 m |-- IntArray.full_shape x m.
Proof.
  intros x n m a H.
  sep_apply (IntArray.missing_i_shape_merge_to_full_shape x n m a H). cancel.
Qed.
