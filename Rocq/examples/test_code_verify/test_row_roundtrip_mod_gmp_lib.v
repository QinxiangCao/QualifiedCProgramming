From Stdlib Require Import ZArith List Lia Ring.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Require Export SimpleC.EE.Applications_human.gmp.ge.ge_gmp_lib.
Import naive_C_Rules.
Local Open Scope Z_scope.

Lemma scale_cancel__inverse_roundtrip : forall p s t x,
  mod_inverse_spec p s t -> 0 <= x < p ->
  (t * ((s * x) mod p)) mod p = x.
Proof.
  intros p s t x [Hp [_ [_ Hinv]]] Hx.
  rewrite Z.mul_mod_idemp_r by lia.
  replace (t * (s * x)) with ((s * t) * x) by ring.
  rewrite <- Z.mul_mod_idemp_l by lia.
  rewrite Hinv, Z.mul_mod_idemp_l by lia.
  rewrite Z.mul_1_l. apply Z.mod_small; exact Hx.
Qed.
Lemma elim_cancel__inverse_roundtrip : forall p y a f b,
  0 < p -> 0 <= y < p -> (f + b) mod p = 0 ->
  (((y - f * a) mod p) - b * a) mod p = y.
Proof.
  intros p y a f b Hp Hy Hsum.
  rewrite Zminus_mod.
  rewrite Z.mod_mod by lia.
  rewrite <- Zminus_mod.
  replace (y - f * a - b * a) with (y - (f + b) * a) by ring.
  rewrite Zminus_mod.
  rewrite <- Z.mul_mod_idemp_l by lia.
  rewrite Hsum, Z.mul_0_l, Z.mod_0_l by lia.
  rewrite Z.sub_0_r, Z.mod_mod by lia.
  apply Z.mod_small; exact Hy.
Qed.
Lemma six_op_identity_on__inverse_roundtrip : forall p n M r1 r2 s t f b,
  0 <= r1 < n -> 0 <= r2 < n -> r1 <> r2 ->
  mat_mod p n (n+1) M -> mod_inverse_spec p s t ->
  (f+b) mod p = 0 ->
  matrix_eq_on n (n+1)
    (matrix_row_swap
      (matrix_row_scale_mod p
        (matrix_row_elim_mod p
          (matrix_row_elim_mod p
            (matrix_row_scale_mod p (matrix_row_swap M r1 r2) r1 s)
            r1 r2 f) r1 r2 b) r1 t) r1 r2) M.
Proof.
  intros p n M r1 r2 s t f b Hr1 Hr2 Hneq [Hp Hmod] Hinv Hsum.
  intros i j Hi Hj.
  unfold matrix_row_swap, matrix_row_scale_mod, matrix_row_elim_mod.
  repeat destruct Z.eq_dec; subst; try contradiction; try reflexivity;
    try (apply scale_cancel__inverse_roundtrip; [exact Hinv | apply Hmod; lia]);
    try (apply elim_cancel__inverse_roundtrip; [exact Hp | apply Hmod; lia | exact Hsum]).
Qed.
Lemma rep_matrix_unique__inverse_roundtrip : forall cols rows M l w,
  0 < cols -> rep_matrix l rows cols M -> rep_matrix w rows cols M -> w = l.
Proof.
  intros cols rows M l w Hcols Hl Hw.
  pose proof (rep_matrix_length l rows cols M Hl) as Hllen.
  pose proof (rep_matrix_length w rows cols M Hw) as Hwlen.
  apply (proj2 (list_eq_ext w l 0)); split; [lia |].
  intros k Hk.
  assert (Hj : 0 <= k mod cols < cols) by (apply Z.mod_pos_bound; lia).
  assert (Hi : 0 <= k / cols < rows).
  { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  assert (Hidx : row_major_index cols (k / cols) (k mod cols) = k).
  { unfold row_major_index. pose proof (Z.div_mod k cols ltac:(lia)). nia. }
  rewrite <- Hidx.
  rewrite (rep_matrix_nth w rows cols M _ _ Hw Hi Hj).
  rewrite (rep_matrix_nth l rows cols M _ _ Hl Hi Hj).
  reflexivity.
Qed.
Lemma copy_nonnull_guard_equiv : forall (count source : Z),
  0 <= count ->
  ((count = 0 \/ source <> 0) <-> (count > 0 -> source <> 0)).
Proof.
  intros count source Hcount; split.
  - intros [H0 | Hsrc] Hpos; [lia | exact Hsrc].
  - intros H. destruct (Z.eq_dec count 0) as [H0 | Hnz].
    + left; exact H0.
    + right; apply H; lia.
Qed.

Lemma matrix_equal_boolean_post_equiv : forall rows cols left right result,
  ((result = 1 /\ matrix_eq_on rows cols left right) \/
   (result = 0 /\ ~ matrix_eq_on rows cols left right)) <->
  (0 <= result <= 1 /\
   (result = 1 -> matrix_eq_on rows cols left right) /\
   (result = 0 -> ~ matrix_eq_on rows cols left right)).
Proof.
  intros rows cols left right result; split.
  - intros [[Hresult Heq] | [Hresult Hneq]]; subst result.
    + split; [lia |]. split; [auto | intros H; lia].
    + split; [lia |]. split; [intros H; lia | auto].
  - intros [Hrange [Htrue Hfalse]].
    destruct (Z.eq_dec result 1) as [Hone | Hnotone].
    + left. split; [exact Hone | apply Htrue; exact Hone].
    + assert (Hzero : result = 0) by lia.
      right. split; [exact Hzero | apply Hfalse; exact Hzero].
Qed.
