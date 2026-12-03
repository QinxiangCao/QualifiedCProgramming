Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap relations.
From FP Require Import PartialOrder_Setoid BourbakiWitt.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

From MonadLib Require Export MonadLib.
Export StateRelMonadErr.
Export MonadNotation.
Local Open Scope monad.

From MonadLib.Examples Require Export union_find_err.

#[export] Instance uf_state_equiv : Equiv uf_state := eq.

Lemma uf_state_equiv_valid :
  forall s1 s2 x,
    equiv s1 s2 ->
    valid s1 x <-> valid s2 x.
Proof.
  intros s1 s2 x Heq.
  cbv [equiv uf_state_equiv] in Heq.
  subst s2.
  reflexivity.
Qed.

Lemma uf_abstract_equiv :
  forall s1 s2 repr_of,
    equiv s1 s2 ->
    uf_abstract s1 repr_of ->
    uf_abstract s2 repr_of.
Proof.
  intros s1 s2 repr_of Heq Habs.
  cbv [equiv uf_state_equiv] in Heq.
  subst s2.
  exact Habs.
Qed.

Lemma merge_valid_equiv :
  forall s1 s2 repr_of x y repr_of',
    equiv s1 s2 ->
    merge (valid s1) repr_of x y repr_of' ->
    merge (valid s2) repr_of x y repr_of'.
Proof.
  intros s1 s2 repr_of x y repr_of' Heq Hmerge.
  cbv [equiv uf_state_equiv] in Heq.
  subst s2.
  exact Hmerge.
Qed.

Definition applyf {A B : Type} (f : A -> B) (a : A) : B := f a.

Definition uf_state_of (n : Z) (parents ranks : list Z) : uf_state :=
  {|
    uf_size := n;
    uf_parent := fun x =>
      if Z_le_dec 0 x then
        if Z_lt_dec x n then Znth x parents 0 else 0
      else 0;
    uf_rank := fun x =>
      if Z_le_dec 0 x then
        if Z_lt_dec x n then Znth x ranks 0 else 0
      else 0;
  |}.

Lemma uf_state_of_parent_read :
  forall n ps rs x,
    0 <= x < n ->
    uf_parent (uf_state_of n ps rs) x = Znth x ps 0.
Proof.
  intros n ps rs x Hx.
  unfold uf_state_of; simpl.
  destruct (Z_le_dec 0 x) as [_ | Hlt].
  - destruct (Z_lt_dec x n) as [_ | Hge].
    + reflexivity.
    + lia.
  - lia.
Qed.

Lemma uf_state_of_rank_read :
  forall n ps rs x,
    0 <= x < n ->
    uf_rank (uf_state_of n ps rs) x = Znth x rs 0.
Proof.
  intros n ps rs x Hx.
  unfold uf_state_of; simpl.
  destruct (Z_le_dec 0 x) as [_ | Hlt].
  - destruct (Z_lt_dec x n) as [_ | Hge].
    + reflexivity.
    + lia.
  - lia.
Qed.

Lemma uf_state_of_set_parent_replace :
  forall n ps rs x p,
    0 <= x < n ->
    Zlength ps = n ->
    set_parent_state x p (uf_state_of n ps rs) =
      uf_state_of n (replace_Znth x p ps) rs.
Proof.
  intros n ps rs x p Hx Hlen.
  unfold set_parent_state, uf_state_of.
  f_equal.
  apply fun_ext1; intros z.
  simpl.
  destruct (Z_le_dec 0 z) as [Hz0 | Hz0].
  - destruct (Z_lt_dec z n) as [Hzn | Hzn].
    + destruct (Z.eq_dec z x) as [Hzx | Hzx].
      * subst z.
        rewrite Znth_replace_Znth_Same; lia.
      * rewrite Znth_replace_Znth_Diff; try lia.
    + destruct (Z.eq_dec z x).
      * lia.
      * reflexivity.
  - destruct (Z.eq_dec z x).
    + lia.
    + reflexivity.
Qed.

Lemma uf_state_of_set_rank_replace :
  forall n ps rs x k,
    0 <= x < n ->
    Zlength rs = n ->
    set_rank_state x k (uf_state_of n ps rs) =
      uf_state_of n ps (replace_Znth x k rs).
Proof.
  intros n ps rs x k Hx Hlen.
  unfold set_rank_state, uf_state_of.
  f_equal.
  apply fun_ext1; intros z.
  simpl.
  destruct (Z_le_dec 0 z) as [Hz0 | Hz0].
  - destruct (Z_lt_dec z n) as [Hzn | Hzn].
    + destruct (Z.eq_dec z x) as [Hzx | Hzx].
      * subst z.
        rewrite Znth_replace_Znth_Same; lia.
      * rewrite Znth_replace_Znth_Diff; try lia.
    + destruct (Z.eq_dec z x).
      * lia.
      * reflexivity.
  - destruct (Z.eq_dec z x).
    + lia.
    + reflexivity.
Qed.

Lemma uf_state_of_inc_rank_replace :
  forall n ps rs x,
    0 <= x < n ->
    Zlength rs = n ->
    inc_rank_state x (uf_state_of n ps rs) =
      uf_state_of n ps (replace_Znth x (Znth x rs 0 + 1) rs).
Proof.
  intros n ps rs x Hx Hlen.
  unfold inc_rank_state.
  rewrite uf_state_of_rank_read by exact Hx.
  apply uf_state_of_set_rank_replace; auto.
Qed.

Lemma uf_find_unfold : equiv uf_find (uf_find_f uf_find).
Proof.
  intros.
  unfold uf_find.
  apply BW_fixpoint'.
  unfold uf_find_f.
  mono_cont_auto.
Qed.

Definition uf_find_after_read (x p : elem) : program uf_state elem :=
  choice
    (assume!! (p = x);; return x)
    (assume!! (p <> x);;
     y <- uf_find p;;
     write_parent x y;;
     return y).

Definition uf_find_after_rec (x : elem) (y : elem) : program uf_state elem :=
  write_parent x y;; return y.

Definition uf_union_after_find_y (rx ry : elem) : program uf_state unit :=
  choice
    (assume!! (rx = ry);; return tt)
    (assume!! (rx <> ry);;
     rx_rank <- read_rank rx;;
     ry_rank <- read_rank ry;;
     choice
       (assume!! (ry_rank < rx_rank);;
        write_parent ry rx)
       (choice
          (assume!! (rx_rank < ry_rank);;
           write_parent rx ry)
          (assume!! (rx_rank = ry_rank);;
           write_parent rx ry;;
           bump_rank ry))).

Definition uf_union_after_find_x (y rx : elem) : program uf_state unit :=
  ry <- uf_find y;;
  uf_union_after_find_y rx ry.

Definition uf_union_after_rank_rx
  (rx ry rx_rank : elem) : program uf_state unit :=
  ry_rank <- read_rank ry;;
  choice
    (assume!! (ry_rank < rx_rank);;
     write_parent ry rx)
    (choice
       (assume!! (rx_rank < ry_rank);;
        write_parent rx ry)
       (assume!! (rx_rank = ry_rank);;
        write_parent rx ry;;
        bump_rank ry)).

Definition uf_union_after_rank_ry
  (rx ry rx_rank ry_rank : elem) : program uf_state unit :=
  choice
    (assume!! (ry_rank < rx_rank);;
     write_parent ry rx)
    (choice
       (assume!! (rx_rank < ry_rank);;
        write_parent rx ry)
       (assume!! (rx_rank = ry_rank);;
        write_parent rx ry;;
        bump_rank ry)).

Lemma replace_Znth_Zlength :
  forall {A : Type} (n : Z) (a : A) l,
    Zlength (replace_Znth n a l) = Zlength l.
Proof.
  intros A n a l.
  rewrite !Zlength_correct.
  f_equal.
  unfold replace_Znth.
  generalize (Z.to_nat n) as m.
  intro m.
  revert l.
  induction m; intros l; destruct l; simpl; auto.
Qed.


Lemma uf_hoare_safe__abstract_specs :
  forall (A : Type) (P : uf_state -> Prop) (c : program uf_state A)
    (Q : A -> uf_state -> Prop) s,
    Hoare P c Q -> P s -> safeExec (equiv s) c Q.
Proof.
  intros A P c Q s Hhoare HP.
  exists s. split; [reflexivity |].
  apply (proj2 (wp_Hoare_iff P Q c) Hhoare s HP).
Qed.
Lemma uf_return_post__abstract_specs :
  forall (A : Type) (a : A) s (Q : A -> uf_state -> Prop),
    safeExec (equiv s) (return a) Q -> Q a s.
Proof.
  intros A a s Q [s1 [Heq Hsafe]].
  change (s = s1) in Heq. subst s1.
  apply (proj1 (wp_ret a Q s)). exact Hsafe.
Qed.
Lemma bump_rank_bound__union_updates :
  forall n ps rs x X,
    0 <= x < n ->
    safeExec (equiv (uf_state_of n ps rs)) (bump_rank x) X ->
    Znth x rs 0 + 1 <= n.
Proof.
  intros n ps rs x X Hx H.
  unfold bump_rank in H at 1; prog_nf in H.
  apply safeExec_assertS_seq in H.
  destruct H as [s [[Hsafe Heq] Hrest]].
  cbv [equiv uf_state_equiv] in Heq.
  subst s.
  unfold rank_bump_safe in Hsafe.
  rewrite uf_state_of_rank_read in Hsafe by exact Hx.
  simpl in Hsafe. tauto.
Qed.
Lemma find_read_safe__find_steps : forall s x X, safeExec (eq s) (uf_find x) X -> safeExec (eq s) (uf_find_after_read x (uf_parent s x)) X.
Proof.
intros s x X H.
apply (safeExec_proequiv _ _ _ _ (uf_find_unfold x)) in H.
unfold uf_find_f, read_parent in H.
prog_nf in H.
unfold safeExec, safe in H.
destruct H as [s0 [Heq H]]. subst s0.
rewrite wp_bind, wp_assertS in H.
cbn beta in H.
destruct H as [Hv H].
apply (proj1 (wp_bind _ _ _ s)) in H.
pose proof (proj1 (wp_get' _ _ s) H (uf_parent s x) eq_refl) as Hget.
clear H. rename Hget into H.
apply (proj1 (wp_bind _ _ _ s)) in H.
apply (proj1 (wp_bind _ _ _ s)) in H.
apply (proj1 (wp_assertS _ _ s)) in H.
destruct H as [Hp H].
apply (proj1 (wp_ret _ _ s)) in H.
exists s. split; [reflexivity|exact H].
Qed.
Lemma find_bind_valid__find_steps : forall (A:Type) s p (k:elem -> program uf_state A) X,
 safeExec (eq s) (bind (uf_find p) k) X -> valid s p.
Proof.
intros A s p k X [s0 [Heq H]]. subst s0.
unfold safe in H.
apply (proj1 (wp_bind _ _ _ s)) in H.
pose proof (proj2 (wp_progequiv _ _ _ (uf_find_unfold p) s) H) as Hbody.
unfold uf_find_f, read_parent in Hbody.
apply (proj1 (wp_bind _ _ _ s)) in Hbody.
apply (proj1 (wp_bind _ _ _ s)) in Hbody.
apply (proj1 (wp_bind _ _ _ s)) in Hbody.
apply (proj1 (wp_assertS _ _ s)) in Hbody.
exact (proj1 Hbody).
Qed.
Lemma find_write_safe__find_steps : forall s x r X, safeExec (eq s) (uf_find_after_rec x r) X ->
 safeExec (eq (set_parent_state x r s)) (ret r) X.
Proof.
intros s x r X H.
unfold uf_find_after_rec, write_parent in H.
prog_nf in H.
destruct H as [s0 [Heq H]]. subst s0.
unfold safe in H.
apply (proj1 (wp_bind _ _ _ s)) in H.
apply (proj1 (wp_assertS _ _ s)) in H.
destruct H as [Hv H].
apply (proj1 (wp_bind _ _ _ s)) in H.
pose proof (proj1 (wp_update' _ _ s) H _ eq_refl) as Hu.
exists (set_parent_state x r s). split; [reflexivity|exact Hu].
Qed.
