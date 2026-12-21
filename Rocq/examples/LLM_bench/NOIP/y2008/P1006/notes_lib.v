From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
From MaxMinLib Require Import MaxMin Interface.
From GraphLib Require Import graph_basic.
From GraphLib.reachable Require Import vpath.
Require Import SimpleC.EE.LLM_bench.Codeforces.GridGraphInstances.
Import ListNotations.
Local Open Scope Z_scope.

(* Concrete classroom vertices, with actual directed adjacency. *)
Definition NotesGrid (m n : Z) : GridGraph :=
  {| gv := fun v => 0 <= fst v < m /\ 0 <= snd v < n;
     ge := fun u v =>
       (fst v = fst u + 1 /\ snd v = snd u) \/
       (fst v = fst u /\ snd v = snd u + 1) |}.

Definition NotesReplyGrid (m n : Z) : GridGraph :=
  {| gv := fun v => 0 <= fst v < m /\ 0 <= snd v < n;
     ge := fun u v =>
       (fst u = fst v + 1 /\ snd u = snd v) \/
       (fst u = fst v /\ snd u = snd v + 1) |}.

Definition NotesScore (a : list Z) (n : Z) (p q : list (Z*Z)) : Z :=
  sum (map (fun v => Znth (fst v*n+snd v) a 0) p) +
  sum (map (fun v => Znth (fst v*n+snd v) a 0) q).

(* This is the original outward/reply problem, independent of any table. *)
Definition NotesRoundTrip (m n : Z) (p q : list (Z*Z)) : Prop :=
  valid_vpath (NotesGrid m n) (0,0) p (m-1,n-1) /\
  valid_vpath (NotesReplyGrid m n) (m-1,n-1) q (0,0) /\
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) p /\
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) q /\
  (forall v, In v p -> In v q -> v = (0,0) \/ v = (m-1,n-1)).

Definition NotesAnswer (a : list Z) (m n answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun pq => NotesRoundTrip m n (fst pq) (snd pq))
    (fun pq => NotesScore a n (fst pq) (snd pq)) answer.

(* Prefixes are actual grid paths; they need not extend to a full solution. *)
Definition NotesPrefixPair (m n t r1 r2 : Z)
    (p q : list (Z*Z)) : Prop :=
  valid_vpath (NotesGrid m n) (0,0) p (r1,t-r1) /\
  valid_vpath (NotesGrid m n) (0,0) q (r2,t-r2) /\
  Zlength p = t+1 /\ Zlength q = t+1 /\
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) p /\
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) q /\
  (forall v, In v p -> In v q -> v = (0,0) \/ v = (m-1,n-1)).

Definition NotesCell (a : list Z) (m n t r1 r2 value : Z) : Prop :=
  (value = -1 /\ forall p q, ~ NotesPrefixPair m n t r1 r2 p q) \/
  max_value_of_subset Z.le
    (fun pq => NotesPrefixPair m n t r1 r2 (fst pq) (snd pq))
    (fun pq => NotesScore a n (fst pq) (snd pq)) value.

(* All earlier layers plus the lexicographic prefix of this layer. *)
Definition NotesTableProgress (a : list Z) (d : list Z)
    (m n t r1 r2 : Z) : Prop :=
  forall s x y,
    0 <= s <= m+n-2 -> 0 <= x < m -> 0 <= y < m ->
    (s < t \/ (s = t /\ (x < r1 \/ (x = r1 /\ y < r2)))) ->
    NotesCell a m n s x y (Znth ((s*m+x)*m+y) d 0) /\
    -1 <= Znth ((s*m+x)*m+y) d 0 <= 200*s.


(* Maximum over the four geometrically possible predecessor row pairs. *)
Definition NotesPredecessorMaximum (d : list Z) (m t r1 r2 best : Z) : Prop :=
  max_value_of_subset Z.le
    (fun xy =>
      0 <= fst xy < m /\ 0 <= snd xy < m /\
      (fst xy = r1 \/ fst xy = r1-1) /\
      (snd xy = r2 \/ snd xy = r2-1))
    (fun xy => Znth (((t-1)*m+fst xy)*m+snd xy) d 0) best.


From Stdlib Require Import Lia Psatz.
Lemma notes_step__cell_recurrence : forall m n u v,
  reachable_basic.step (NotesGrid m n) u v ->
  ((fst v = fst u + 1 /\ snd v = snd u) \/
   (fst v = fst u /\ snd v = snd u + 1)) /\
  (0 <= fst u < m /\ 0 <= snd u < n) /\
  (0 <= fst v < m /\ 0 <= snd v < n).
Proof.
  intros m n u v [e H].
  change (gstep_aux (NotesGrid m n) e u v) in H.
  unfold gstep_aux, NotesGrid in H; simpl in H; tauto.
Qed.
Lemma notes_make_step__cell_recurrence : forall m n u v,
  ((fst v = fst u + 1 /\ snd v = snd u) \/
   (fst v = fst u /\ snd v = snd u + 1)) ->
  (0 <= fst u < m /\ 0 <= snd u < n) ->
  (0 <= fst v < m /\ 0 <= snd v < n) ->
  reachable_basic.step (NotesGrid m n) u v.
Proof.
  intros m n u v H Hu Hv. exists (u,v).
  change (gstep_aux (NotesGrid m n) (u,v) u v).
  unfold gstep_aux, NotesGrid; simpl; tauto.
Qed.
Lemma notes_prefix_level__cell_recurrence : forall m n u p v,
  valid_vpath (NotesGrid m n) u p v ->
  fst v + snd v = fst u + snd u + Zlength p - 1 /\
  Forall (fun w => fst w + snd w <= fst v + snd v) p.
Proof.
  intros m n.
  apply (valid_vpath_ind_n1 (NotesGrid m n)).
  - intros v. rewrite Zlength_cons, Zlength_nil. split; [lia|].
    constructor; [lia|constructor].
  - intros u p v w Hp [He Hl] Hs.
    pose proof (notes_step__cell_recurrence m n v w Hs) as [Hs' _].
    assert (Hinc : fst w + snd w = fst v + snd v + 1) by (destruct Hs' as [[? ?]|[? ?]]; lia).
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    split; [lia|]. apply Forall_app; split.
    + eapply Forall_impl; [|exact Hl]. simpl; intros; lia.
    + constructor; [lia|constructor].
Qed.
Lemma notes_path_trim__cell_recurrence : forall m n t r p,
  1 <= t -> valid_vpath (NotesGrid m n) (0,0) p (r,t-r) ->
  Zlength p = t+1 ->
  exists p0 x, p = p0 ++ [(r,t-r)] /\
    valid_vpath (NotesGrid m n) (0,0) p0 (x,t-1-x) /\
    Zlength p0 = t /\ 0 <= x < m /\ (x=r \/ x=r-1).
Proof.
  intros m n t r p Ht Hp Hlen.
  destruct (valid_vpath_inv_n1 _ _ _ _ Hp) as [[Heq Heq']|[p0 [[x c] [Heq [Hpath Hstep]]]]].
  - subst p. rewrite Zlength_cons, Zlength_nil in Hlen. lia.
  - pose proof (notes_step__cell_recurrence m n (x,c) (r,t-r) Hstep) as [Hs [Hbounds _]].
    simpl in Hs, Hbounds.
    assert (Ec : c=t-1-x) by (destruct Hs as [[? ?]|[? ?]]; lia).
    exists p0,x. subst c. split; [exact Heq|]. split; [exact Hpath|].
    rewrite Heq, Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    repeat split; lia.
Qed.
Lemma notes_prefix_split_last__cell_recurrence : forall m n t r1 r2 p q,
  1 <= t -> NotesPrefixPair m n t r1 r2 p q ->
  exists p0 q0 x y,
    p = p0 ++ [(r1,t-r1)] /\ q = q0 ++ [(r2,t-r2)] /\
    0 <= x < m /\ 0 <= y < m /\
    (x=r1 \/ x=r1-1) /\ (y=r2 \/ y=r2-1) /\
    NotesPrefixPair m n (t-1) x y p0 q0.
Proof.
  intros m n t r1 r2 p q Ht [Hp [Hq [Hlp [Hlq [Hbp [Hbq Hd]]]]]].
  destruct (notes_path_trim__cell_recurrence m n t r1 p Ht Hp Hlp)
    as [p0 [x [Ep [Hpx [Hlx [Hbx Hx]]]]]].
  destruct (notes_path_trim__cell_recurrence m n t r2 q Ht Hq Hlq)
    as [q0 [y [Eq [Hqy [Hly [Hby Hy]]]]]].
  exists p0,q0,x,y.
  split; [exact Ep|]. split; [exact Eq|].
  split; [exact Hbx|]. split; [exact Hby|].
  split; [exact Hx|]. split; [exact Hy|].
  unfold NotesPrefixPair.
  split; [exact Hpx|]. split; [exact Hqy|].
  split; [lia|]. split; [lia|].
  split; [rewrite Ep, Forall_app in Hbp; tauto|].
  split; [rewrite Eq, Forall_app in Hbq; tauto|].
  intros v Hvp Hvq. apply Hd; rewrite ?Ep, ?Eq; apply in_or_app; left; assumption.
Qed.
Lemma notes_score_append__cell_recurrence : forall a n p q u v,
 NotesScore a n (p++[u]) (q++[v]) = NotesScore a n p q +
 Znth (fst u*n+snd u) a 0 + Znth (fst v*n+snd v) a 0.
Proof.
  intros. unfold NotesScore. rewrite !map_app, !sum_app. simpl. lia.
Qed.
Lemma notes_list_nonnegative__cell_recurrence : forall a n m p,
 (forall r c, 0<=r<m -> 0<=c<n -> 0<=Znth (r*n+c) a 0) ->
 Forall (fun v => 0<=fst v<m /\ 0<=snd v<n) p ->
 0 <= sum (map (fun v => Znth (fst v*n+snd v) a 0) p).
Proof.
 intros a n m p Hw Hp. induction Hp as [|v p [Hr Hc] Hp IH]; simpl; [lia|].
 pose proof (Hw (fst v) (snd v) Hr Hc). lia.
Qed.
Lemma notes_prefix_score_nonnegative__cell_recurrence : forall a m n t x y p q,
 (forall r c, 0<=r<m -> 0<=c<n -> 0<=Znth (r*n+c) a 0) ->
 NotesPrefixPair m n t x y p q -> 0<=NotesScore a n p q.
Proof.
 intros a m n t x y p q Hw [_ [_ [_ [_ [Hp [Hq _]]]]]].
 unfold NotesScore.
 pose proof (notes_list_nonnegative__cell_recurrence a n m p Hw Hp).
 pose proof (notes_list_nonnegative__cell_recurrence a n m q Hw Hq). lia.
Qed.
Lemma notes_path_end_in__cell_recurrence : forall m n u p v,
 valid_vpath (NotesGrid m n) u p v -> In v p.
Proof.
 intros m n u p v H. destruct (valid_vpath_end _ _ _ _ H) as [p0 ->].
 apply in_or_app; right; simpl; auto.
Qed.
Lemma notes_path_append__cell_recurrence : forall m n t r x p,
 valid_vpath (NotesGrid m n) (0,0) p (x,t-1-x) ->
 Forall (fun v => 0<=fst v<m /\ 0<=snd v<n) p ->
 (x=r \/ x=r-1) -> 0<=r<m -> 0<=t-r<n ->
 valid_vpath (NotesGrid m n) (0,0) (p++[(r,t-r)]) (r,t-r).
Proof.
 intros m n t r x p Hp Hb Hx Hr Hc.
 eapply valid_vpath_snoc; [exact Hp|].
 apply notes_make_step__cell_recurrence.
 - simpl. destruct Hx; [right|left]; split; lia.
 - rewrite Forall_forall in Hb. apply Hb.
   eapply notes_path_end_in__cell_recurrence; exact Hp.
 - simpl; tauto.
Qed.
Lemma notes_prefix_append__cell_recurrence : forall m n t r1 r2 x y p q,
 NotesPrefixPair m n (t-1) x y p q ->
 (x=r1 \/ x=r1-1) -> (y=r2 \/ y=r2-1) ->
 0<=r1<m -> 0<=r2<m -> 0<=t-r1<n -> 0<=t-r2<n ->
 (r1<>r2 \/ t=m+n-2) ->
 NotesPrefixPair m n t r1 r2 (p++[(r1,t-r1)]) (q++[(r2,t-r2)]).
Proof.
 intros m n t r1 r2 x y p q [Hp [Hq [Hlp [Hlq [Hbp [Hbq Hd]]]]]]
   Hx Hy Hr1 Hr2 Hc1 Hc2 Hdistinct.
 pose proof (notes_prefix_level__cell_recurrence m n (0,0) p (x,t-1-x) Hp) as [_ Hlevp].
 pose proof (notes_prefix_level__cell_recurrence m n (0,0) q (y,t-1-y) Hq) as [_ Hlevq].
 rewrite Forall_forall in Hlevp, Hlevq.
 unfold NotesPrefixPair. split.
 - eapply notes_path_append__cell_recurrence; eauto.
 - split.
   + eapply notes_path_append__cell_recurrence; eauto.
   + split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia|].
     split; [rewrite Zlength_app, Zlength_cons, Zlength_nil; lia|].
     split; [apply Forall_app; split; [exact Hbp|]; constructor; [simpl; tauto|constructor]|].
     split; [apply Forall_app; split; [exact Hbq|]; constructor; [simpl; tauto|constructor]|].
     intros v Hvp Hvq.
     apply in_app_or in Hvp; apply in_app_or in Hvq.
     destruct Hvp as [Hvp|[Evp|F]], Hvq as [Hvq|[Evq|F']]; try contradiction.
     * apply Hd; assumption.
     * subst v. specialize (Hlevp (r2,t-r2) Hvp). simpl in Hlevp. lia.
     * subst v. specialize (Hlevq (r1,t-r1) Hvq). simpl in Hlevq. lia.
     * assert (Er : r1=r2) by congruence.
       destruct Hdistinct as [Hne|Ht]; [contradiction|].
       right. subst v. f_equal; lia.
Qed.
Lemma notes_cell_upper__cell_recurrence : forall a m n t x y value p q,
 NotesCell a m n t x y value -> NotesPrefixPair m n t x y p q ->
 NotesScore a n p q <= value.
Proof.
 intros a m n t x y value p q [[_ Hno]|[pq [[Hpq Hmax] E]]] Hp.
 - exfalso. apply (Hno p q); exact Hp.
 - specialize (Hmax (p,q) Hp). simpl in Hmax. lia.
Qed.
Lemma notes_cell_attain__cell_recurrence : forall a m n t x y value,
 0<=value -> NotesCell a m n t x y value ->
 exists p q, NotesPrefixPair m n t x y p q /\ NotesScore a n p q=value.
Proof.
 intros a m n t x y value Hv [[E _]|[[p q] [[Hpq Hmax] E]]].
 - lia.
 - exists p,q; exact (conj Hpq E).
Qed.
Lemma notes_cell_four_predecessors__cell_recurrence : forall a d m n t r1 r2 best,
 1<=t -> t<=m+n-2 -> 0<=r1<m -> 0<=r2<m ->
 0<=t-r1<n -> 0<=t-r2<n -> (r1<>r2 \/ t=m+n-2) ->
 (forall r c, 0<=r<m -> 0<=c<n -> 0<=Znth (r*n+c) a 0) ->
 NotesTableProgress a d m n t 0 0 ->
 NotesPredecessorMaximum d m t r1 r2 best ->
 (best<0 -> NotesCell a m n t r1 r2 (-1)) /\
 (0<=best -> NotesCell a m n t r1 r2
   (best + Znth (r1*n+(t-r1)) a 0 + Znth (r2*n+(t-r2)) a 0)).
Proof.
 intros a d m n t r1 r2 best Ht Hend Hr1 Hr2 Hc1 Hc2 Hd Hw Hprog Hbest.
 assert (Hprev : forall x y, 0<=x<m -> 0<=y<m ->
   NotesCell a m n (t-1) x y (Znth (((t-1)*m+x)*m+y) d 0)).
 { intros x y Hx Hy. apply (Hprog (t-1) x y); try lia; auto. }
 destruct Hbest as [[bx b_y] [[Hxy Hmax] Ebest]]. simpl in Hxy, Ebest.
 assert (Hbound : forall x y, 0<=x<m -> 0<=y<m ->
   (x=r1 \/ x=r1-1) -> (y=r2 \/ y=r2-1) ->
   Znth (((t-1)*m+x)*m+y) d 0 <= best).
 { intros x y Hx Hy Hxx Hyy.
   pose proof (Hmax (x,y) (conj Hx (conj Hy (conj Hxx Hyy)))) as Hb. simpl in Hb. lia. }
 split.
 - intros Hnegative. left. split; [reflexivity|].
   intros p q Hpq.
   destruct (notes_prefix_split_last__cell_recurrence m n t r1 r2 p q Ht Hpq)
    as [p0 [q0 [x [y [Ep [Eq [Hx [Hy [Hxx [Hyy Hpair]]]]]]]]]].
   pose proof (notes_cell_upper__cell_recurrence a m n (t-1) x y
     (Znth (((t-1)*m+x)*m+y) d 0) p0 q0 (Hprev x y Hx Hy) Hpair).
   pose proof (notes_prefix_score_nonnegative__cell_recurrence a m n (t-1) x y p0 q0 Hw Hpair).
   pose proof (Hbound x y Hx Hy Hxx Hyy). lia.
 - intros Hpositive.
   destruct Hxy as [Hbx [Hby [Hbxx Hbyy]]].
   assert (Hcell : NotesCell a m n (t-1) bx b_y best).
   { rewrite <- Ebest. apply Hprev; assumption. }
   destruct (notes_cell_attain__cell_recurrence a m n (t-1) bx b_y best Hpositive Hcell)
     as [p0 [q0 [Hpair Escore]]].
   right. exists (p0++[(r1,t-r1)],q0++[(r2,t-r2)]).
   split.
   + split.
     * simpl. eapply notes_prefix_append__cell_recurrence; eauto.
     * intros [p q] Hpq. simpl in Hpq |- *.
       destruct (notes_prefix_split_last__cell_recurrence m n t r1 r2 p q Ht Hpq)
        as [p1 [q1 [x [y [Ep [Eq [Hx [Hy [Hxx [Hyy Hpair1]]]]]]]]]].
       pose proof (notes_cell_upper__cell_recurrence a m n (t-1) x y
         (Znth (((t-1)*m+x)*m+y) d 0) p1 q1 (Hprev x y Hx Hy) Hpair1).
       pose proof (Hbound x y Hx Hy Hxx Hyy).
       rewrite Ep, Eq, !notes_score_append__cell_recurrence. simpl. lia.
   + simpl. rewrite notes_score_append__cell_recurrence. simpl. lia.
Qed.
Lemma notes_outward_path_level_length__final_result : forall m n u p v,
  valid_vpath (NotesGrid m n) u p v ->
  Zlength p = fst v + snd v - (fst u + snd u) + 1.
Proof.
  intros m n.
  apply (valid_vpath_ind_1n (NotesGrid m n)).
  - intros v. rewrite Zlength_cons, Zlength_nil. lia.
  - intros u v p w [e He] Hp IH.
    change (u = fst e /\ v = snd e /\
      ((fst v = fst u+1 /\ snd v = snd u) \/
       (fst v = fst u /\ snd v = snd u+1)) /\
      (0 <= fst u < m /\ 0 <= snd u < n) /\
      (0 <= fst v < m /\ 0 <= snd v < n)) in He.
    rewrite Zlength_cons. destruct He as [_ [_ [He _]]]. destruct He; lia.
Qed.
Lemma notes_reverse_path__final_result : forall (g h : GridGraph),
  (forall u v, reachable_basic.step g u v -> reachable_basic.step h v u) ->
  forall u p v, valid_vpath g u p v -> valid_vpath h v (rev p) u.
Proof.
  intros g h Hr. apply (valid_vpath_ind_1n g).
  - intros v. simpl. apply valid_vpath_empty.
  - intros u v p w Hs Hp IH. simpl. eapply valid_vpath_snoc; eauto.
Qed.
Lemma notes_grid_reverse_step__final_result : forall m n u v,
  reachable_basic.step (NotesGrid m n) u v <-> reachable_basic.step (NotesReplyGrid m n) v u.
Proof.
  intros m n u v. split; intros [e He].
  - exists (v,u). simpl in He |- *. unfold gstep_aux in He |- *. simpl in He |- *.
    destruct He as [_ [_ [Ha [Hu Hv]]]]. repeat split; auto; tauto.
  - exists (u,v). simpl in He |- *. unfold gstep_aux in He |- *. simpl in He |- *.
    destruct He as [_ [_ [Ha [Hv Hu]]]]. repeat split; auto; tauto.
Qed.
Lemma notes_reply_reverse__final_result : forall m n p q,
  2 <= m -> 2 <= n ->
  (NotesRoundTrip m n p q <->
   NotesPrefixPair m n (m+n-2) (m-1) (m-1) p (rev q)).
Proof.
  intros m n p q Hm Hn.
  unfold NotesRoundTrip, NotesPrefixPair.
  replace (m+n-2-(m-1)) with (n-1) by lia.
  split.
  - intros [Hp [Hq [Hbp [Hbq Hd]]]].
    assert (Hr : valid_vpath (NotesGrid m n) (0,0) (rev q) (m-1,n-1)).
    { eapply notes_reverse_path__final_result; [|exact Hq].
      intros u v H. apply notes_grid_reverse_step__final_result. exact H. }
    repeat split; auto.
    + pose proof (notes_outward_path_level_length__final_result _ _ _ _ _ Hp). simpl in *. lia.
    + pose proof (notes_outward_path_level_length__final_result _ _ _ _ _ Hr). simpl in *. lia.
    + apply Forall_forall. intros v Hv. apply Forall_forall with (x:=v) in Hbq; auto.
      exact (proj2 (in_rev q v) Hv).
    + intros v Hv Hvr. apply Hd; auto. exact (proj2 (in_rev q v) Hvr).
  - intros [Hp [Hr [Hlp [Hlq [Hbp [Hbr Hd]]]]]].
    assert (Hq : valid_vpath (NotesReplyGrid m n) (m-1,n-1) q (0,0)).
    { rewrite <- (rev_involutive q). eapply notes_reverse_path__final_result; [|exact Hr].
      intros u v H. apply notes_grid_reverse_step__final_result. exact H. }
    repeat split; auto.
    + apply Forall_forall. intros v Hv. apply Forall_forall with (x:=v) in Hbr; auto.
      exact (proj1 (in_rev q v) Hv).
    + intros v Hv Hvq. apply Hd; auto. exact (proj1 (in_rev q v) Hvq).
Qed.
Lemma notes_sum_reverse__final_result : forall l, sum (rev l) = sum l.
Proof.
  induction l as [|x l IH]; simpl; auto. rewrite sum_app. simpl. lia.
Qed.
Lemma notes_score_reverse__final_result : forall a n p q,
  NotesScore a n p (rev q) = NotesScore a n p q.
Proof.
  intros. unfold NotesScore. rewrite map_rev, notes_sum_reverse__final_result. reflexivity.
Qed.
Lemma notes_seq_path__final_result : forall (g : GridGraph) (f : Z -> Z*Z) k,
  (forall i, 0 <= i < Z.of_nat k -> reachable_basic.step g (f i) (f (i+1))) ->
  valid_vpath g (f 0) (map (fun i => f (Z.of_nat i)) (seq 0 (S k))) (f (Z.of_nat k)).
Proof.
  intros g f k. induction k as [|k IH]; intros Hs.
  - simpl. apply valid_vpath_empty.
  - rewrite seq_S, map_app. simpl map.
    replace (0 + S k)%nat with (S k) by lia.
    eapply valid_vpath_snoc.
    + apply IH. intros i Hi. apply Hs. lia.
    + replace (Z.of_nat (S k)) with (Z.of_nat k+1) by lia.
      apply Hs. lia.
Qed.
Lemma notes_outward_step__final_result : forall m n u v,
  (0 <= fst u < m /\ 0 <= snd u < n) ->
  (0 <= fst v < m /\ 0 <= snd v < n) ->
  ((fst v = fst u+1 /\ snd v = snd u) \/
   (fst v = fst u /\ snd v = snd u+1)) ->
  reachable_basic.step (NotesGrid m n) u v.
Proof.
  intros m n u v Hu Hv He. exists (u,v).
  simpl. unfold gstep_aux. simpl. tauto.
Qed.
Lemma notes_boundary_pair_exists__final_result : forall m n,
  2 <= m -> 2 <= n ->
  exists p q, NotesPrefixPair m n (m+n-2) (m-1) (m-1) p q.
Proof.
  intros m n Hm Hn.
  set (e := m+n-2).
  set (f := fun i : Z => if i <? n then (0,i) else (i-(n-1),n-1)).
  set (g := fun i : Z => if i <? m then (i,0) else (m-1,i-(m-1))).
  assert (Bf : forall i, 0 <= i <= e -> 0 <= fst (f i) < m /\ 0 <= snd (f i) < n).
  { intros i Hi. unfold f, e in *. destruct (Z.ltb_spec i n); simpl; lia. }
  assert (Bg : forall i, 0 <= i <= e -> 0 <= fst (g i) < m /\ 0 <= snd (g i) < n).
  { intros i Hi. unfold g, e in *. destruct (Z.ltb_spec i m); simpl; lia. }
  assert (Sf : forall i, 0 <= i < e -> reachable_basic.step (NotesGrid m n) (f i) (f (i+1))).
  { intros i Hi. apply notes_outward_step__final_result; try (apply Bf; lia).
    unfold f. destruct (Z.ltb_spec i n); destruct (Z.ltb_spec (i+1) n); simpl;
    (left; split; lia) || (right; split; lia). }
  assert (Sg : forall i, 0 <= i < e -> reachable_basic.step (NotesGrid m n) (g i) (g (i+1))).
  { intros i Hi. apply notes_outward_step__final_result; try (apply Bg; lia).
    unfold g. destruct (Z.ltb_spec i m); destruct (Z.ltb_spec (i+1) m); simpl;
    (left; split; lia) || (right; split; lia). }
  set (k := Z.to_nat e).
  assert (Hk : Z.of_nat k = e) by (unfold k,e; lia).
  assert (F0 : f 0 = (0,0)) by (unfold f; destruct (Z.ltb_spec 0 n); [reflexivity|lia]).
  assert (G0 : g 0 = (0,0)) by (unfold g; destruct (Z.ltb_spec 0 m); [reflexivity|lia]).
  assert (Fe : f (Z.of_nat k) = (m-1,n-1)).
  { rewrite Hk. unfold f,e. destruct (Z.ltb_spec (m+n-2) n); [lia|]. f_equal; lia. }
  assert (Ge : g (Z.of_nat k) = (m-1,n-1)).
  { rewrite Hk. unfold g,e. destruct (Z.ltb_spec (m+n-2) m); [lia|]. f_equal; lia. }
  set (p := map (fun i => f (Z.of_nat i)) (seq 0 (S k))).
  set (q := map (fun i => g (Z.of_nat i)) (seq 0 (S k))).
  assert (Hp : valid_vpath (NotesGrid m n) (0,0) p (m-1,n-1)).
  { rewrite <- F0, <- Fe. apply notes_seq_path__final_result. rewrite Hk. exact Sf. }
  assert (Hq : valid_vpath (NotesGrid m n) (0,0) q (m-1,n-1)).
  { rewrite <- G0, <- Ge. apply notes_seq_path__final_result. rewrite Hk. exact Sg. }
  assert (Hbp : Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) p).
  { apply Forall_forall. intros v Hv. unfold p in Hv.
    apply in_map_iff in Hv as [i [<- Hi]]. apply in_seq in Hi. apply Bf. lia. }
  assert (Hbq : Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) q).
  { apply Forall_forall. intros v Hv. unfold q in Hv.
    apply in_map_iff in Hv as [i [<- Hi]]. apply in_seq in Hi. apply Bg. lia. }
  exists p,q. unfold NotesPrefixPair.
  replace (e-(m-1)) with (n-1) by (unfold e; lia).
  repeat split; auto.
  - pose proof (notes_outward_path_level_length__final_result _ _ _ _ _ Hp). simpl in *. unfold e. lia.
  - pose proof (notes_outward_path_level_length__final_result _ _ _ _ _ Hq). simpl in *. unfold e. lia.
  - intros v Hvp Hvq. unfold p in Hvp. unfold q in Hvq.
    apply in_map_iff in Hvp as [i [Hfi Hi]].
    apply in_map_iff in Hvq as [j [Hgj Hj]].
    apply in_seq in Hi. apply in_seq in Hj.
    unfold f in Hfi. unfold g in Hgj.
    destruct (Z.ltb_spec (Z.of_nat i) n); destruct (Z.ltb_spec (Z.of_nat j) m);
    assert (Hx := f_equal (@fst Z Z) (eq_trans Hfi (eq_sym Hgj)));
    assert (Hy := f_equal (@snd Z Z) (eq_trans Hfi (eq_sym Hgj)));
    simpl in Hx, Hy; rewrite <- Hfi; ((left; f_equal; lia) || (right; f_equal; lia)).
Qed.
Lemma notes_score_nonnegative__final_result : forall a m n p q,
  (forall r c, 0 <= r < m -> 0 <= c < n -> 0 <= Znth (r*n+c) a 0) ->
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) p ->
  Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) q ->
  0 <= NotesScore a n p q.
Proof.
  intros a m n p q Hw Hp Hq.
  assert (Hsum : forall l, Forall (fun v => 0 <= fst v < m /\ 0 <= snd v < n) l ->
    0 <= sum (map (fun v => Znth (fst v*n+snd v) a 0) l)).
  { intros l Hl. induction Hl as [|v l [Hr Hc] Hl IH]; simpl; [lia|].
    pose proof (Hw _ _ Hr Hc). lia. }
  unfold NotesScore. pose proof (Hsum _ Hp). pose proof (Hsum _ Hq). lia.
Qed.
Lemma notes_final_cell_answer__final_result : forall a m n value,
  2 <= m -> 2 <= n ->
  (forall r c, 0 <= r < m -> 0 <= c < n -> 0 <= Znth (r*n+c) a 0) ->
  NotesCell a m n (m+n-2) (m-1) (m-1) value ->
  NotesAnswer a m n value /\ 0 <= value.
Proof.
  intros a m n value Hm Hn Hw Hcell.
  destruct Hcell as [[He Hnone]|Hmax].
  - destruct (notes_boundary_pair_exists__final_result m n Hm Hn) as [p [q Hp]].
    exfalso. exact (Hnone p q Hp).
  - unfold max_value_of_subset, max_object_of_subset in Hmax.
    destruct Hmax as [[p q] [[Hp Hub] He]]. simpl in Hp, Hub, He.
    assert (Hround : NotesRoundTrip m n p (rev q)).
    { apply notes_reply_reverse__final_result; auto. rewrite rev_involutive. exact Hp. }
    split.
    + unfold NotesAnswer, max_value_of_subset, max_object_of_subset.
      exists (p,rev q). simpl. split.
      * split; [exact Hround|]. intros [r s] Hrs. simpl in *.
        apply notes_reply_reverse__final_result in Hrs; auto.
        specialize (Hub (r,rev s) Hrs). simpl in Hub.
        rewrite !notes_score_reverse__final_result in *. exact Hub.
      * rewrite notes_score_reverse__final_result. exact He.
    + destruct Hp as [_ [_ [_ [_ [Hbp [Hbq _]]]]]].
      pose proof (notes_score_nonnegative__final_result a m n p q Hw Hbp Hbq). lia.
Qed.
Lemma notes_completed_cell__final_result : forall a d m n t,
  2 <= m -> 2 <= n -> m+n-2 < t -> NotesTableProgress a d m n t 0 0 ->
  let i := (((m+n-2)*m+m-1)*m+m-1) in
  NotesCell a m n (m+n-2) (m-1) (m-1) (Znth i d 0) /\
  -1 <= Znth i d 0 <= 200*(m+n-2).
Proof.
  intros a d m n t Hm Hn Ht Hp. simpl.
  replace (((m+n-2)*m+m-1)*m+m-1) with (((m+n-2)*m+(m-1))*m+(m-1)) by ring.
  apply Hp; lia.
Qed.
Lemma notes_singleton_path__initial_layer : forall m n r p,
  Zlength p = 1 ->
  valid_vpath (NotesGrid m n) (0,0) p (r,0-r) ->
  r = 0 /\ p = [(0,0)].
Proof.
  intros m n r p Hl Hp.
  destruct p as [|u p].
  - rewrite Zlength_nil in Hl; lia.
  - destruct p as [|v p].
    + apply valid_vpath_empty_inv in Hp.
      destruct Hp as [Hu Hr]. rewrite <- Hu in Hr.
      inversion Hr; subst r. split; [reflexivity|]. rewrite <- Hu; reflexivity.
    + rewrite !Zlength_cons in Hl.
      pose proof (Zlength_nonneg p); lia.
Qed.
Lemma notes_prefix_zero__initial_layer : forall m n x y p q,
  2 <= m -> 2 <= n ->
  (NotesPrefixPair m n 0 x y p q <->
    x = 0 /\ y = 0 /\ p = [(0,0)] /\ q = [(0,0)]).
Proof.
  intros m n x y p q Hm Hn; split.
  - intros [Hp [Hq [Hlp [Hlq Hrest]]]].
    destruct (notes_singleton_path__initial_layer m n x p Hlp Hp).
    destruct (notes_singleton_path__initial_layer m n y q Hlq Hq).
    auto.
  - intros [-> [-> [-> ->]]].
    unfold NotesPrefixPair; simpl.
    split; [apply valid_vpath_empty|].
    split; [apply valid_vpath_empty|].
    split; [reflexivity|]. split; [reflexivity|].
    split; [repeat constructor; simpl; lia|].
    split; [repeat constructor; simpl; lia|].
    intros v [Hv|Hv] Hq; [left; symmetry; exact Hv|contradiction].
Qed.
Lemma notes_zero_cell__initial_layer : forall a m n x y,
  2 <= m -> 2 <= n -> Znth 0 a 0 = 0 ->
  NotesCell a m n 0 x y
    (if Z.eq_dec x 0 then if Z.eq_dec y 0 then 0 else -1 else -1).
Proof.
  intros a m n x y Hm Hn Ha.
  destruct (Z.eq_dec x 0) as [->|Hx];
    [destruct (Z.eq_dec y 0) as [->|Hy]|].
  - right. unfold max_value_of_subset, max_object_of_subset.
    exists ([(0,0)],[(0,0)]); simpl.
    split.
    + split.
      * apply (proj2 (notes_prefix_zero__initial_layer m n 0 0 _ _ Hm Hn)); auto.
      * intros [p q] Hp; simpl in *.
        apply (proj1 (notes_prefix_zero__initial_layer m n 0 0 p q Hm Hn)) in Hp.
        destruct Hp as [_ [_ [-> ->]]]. unfold NotesScore; simpl.
        rewrite Ha; lia.
    + unfold NotesScore; simpl. rewrite Ha; lia.
  - left; split; [reflexivity|]. intros p q Hp.
    apply (proj1 (notes_prefix_zero__initial_layer m n 0 y p q Hm Hn)) in Hp.
    tauto.
  - left; split; [reflexivity|]. intros p q Hp.
    apply (proj1 (notes_prefix_zero__initial_layer m n x y p q Hm Hn)) in Hp.
    tauto.
Qed.
Lemma notes_prefix_endpoint_member__invalid_prefix :
  forall m n t r1 r2 p q,
    NotesPrefixPair m n t r1 r2 p q ->
    In (r1,t-r1) p /\ In (r2,t-r2) q /\
    (0 <= r1 < m /\ 0 <= t-r1 < n) /\
    (0 <= r2 < m /\ 0 <= t-r2 < n).
Proof.
  intros m n t r1 r2 p q Hpair.
  destruct Hpair as [Hp [Hq [Hlp [Hlq [Hbp [Hbq Hd]]]]]].
  assert (Hip : In (r1,t-r1) p).
  { destruct (valid_vpath_end _ _ _ _ Hp) as [p' ->].
    apply in_or_app. right. simpl. auto. }
  assert (Hiq : In (r2,t-r2) q).
  { destruct (valid_vpath_end _ _ _ _ Hq) as [q' ->].
    apply in_or_app. right. simpl. auto. }
  rewrite Forall_forall in Hbp, Hbq.
  specialize (Hbp _ Hip). specialize (Hbq _ Hiq).
  simpl in Hbp, Hbq. tauto.
Qed.
Lemma notes_predecessor_bounds__pred_a : forall a d m n t x y,
  1 <= t -> t <= m+n-2 -> 0 <= x < m -> 0 <= y < m ->
  NotesTableProgress a d m n t 0 0 ->
  -1 <= Znth (((t-1)*m+x)*m+y) d 0 <= 200*(t-1).
Proof.
  intros a d m n t x y Ht Htmax Hx Hy Hprogress.
  specialize (Hprogress (t-1) x y ltac:(lia) Hx Hy ltac:(left; lia)).
  exact (proj2 Hprogress).
Qed.
Lemma notes_four_candidate_max__pred_a : forall d m t r1 r2 best x y,
  0 <= x < m -> 0 <= y < m ->
  (x = r1 \/ x = r1-1) -> (y = r2 \/ y = r2-1) ->
  Znth (((t-1)*m+x)*m+y) d 0 = best ->
  Znth (((t-1)*m+r1)*m+r2) d 0 <= best ->
  Znth (((t-1)*m+(r1-1))*m+r2) d 0 <= best ->
  Znth (((t-1)*m+r1)*m+(r2-1)) d 0 <= best ->
  Znth (((t-1)*m+(r1-1))*m+(r2-1)) d 0 <= best ->
  NotesPredecessorMaximum d m t r1 r2 best.
Proof.
  intros d m t r1 r2 best x y Hx Hy Hxc Hyc Heq H00 H10 H01 H11.
  unfold NotesPredecessorMaximum, max_value_of_subset, max_object_of_subset.
  exists (x,y); cbn; split; [split|exact Heq].
  - change (0 <= x < m /\ 0 <= y < m /\
      (x = r1 \/ x = r1-1) /\ (y = r2 \/ y = r2-1)). tauto.
  - intros [u v] Hu; cbn in Hu |- *.
    change (0 <= u < m /\ 0 <= v < m /\
      (u = r1 \/ u = r1-1) /\ (v = r2 \/ v = r2-1)) in Hu.
    destruct Hu as [Hu [Hv [Huc Hvc]]].
    destruct Huc as [Huc | Huc]; destruct Hvc as [Hvc | Hvc];
      subst u; subst v; lia.
Qed.
Lemma notes_four_candidate_max__pred_boundary :
  forall d m t r1 r2 best x y,
  0 <= r1 < m -> 0 <= r2 < m ->
  0 <= x < m -> 0 <= y < m ->
  (x = r1 \/ x = r1-1) -> (y = r2 \/ y = r2-1) ->
  Znth (((t-1)*m+x)*m+y) d 0 = best ->
  Znth (((t-1)*m+r1)*m+r2) d 0 <= best ->
  (0 < r2 -> Znth (((t-1)*m+r1)*m+(r2-1)) d 0 <= best) ->
  (0 < r1 -> Znth (((t-1)*m+(r1-1))*m+r2) d 0 <= best) ->
  (0 < r1 -> 0 < r2 -> Znth (((t-1)*m+(r1-1))*m+(r2-1)) d 0 <= best) ->
  NotesPredecessorMaximum d m t r1 r2 best.
Proof.
  intros d m t r1 r2 best x y Hr1 Hr2 Hx Hy Hxc Hyc Heq H00 H01 H10 H11.
  unfold NotesPredecessorMaximum, max_value_of_subset, max_object_of_subset.
  exists (x,y). simpl. split; [split | exact Heq].
  - repeat split; tauto.
  - intros [u v] [Hu [Hv [Huc Hvc]]]. simpl in *.
    rewrite Heq. destruct Huc as [-> | ->]; destruct Hvc as [-> | ->].
    + exact H00.
    + apply H01. lia.
    + apply H10. lia.
    + apply H11; lia.
Qed.
Lemma notes_table_entry_bounds__bounds_normal :
  forall (a d : list Z) m n t x y,
    2 <= m <= 50 -> 2 <= n <= 50 -> 1 <= t <= m+n-2 ->
    0 <= x < m -> 0 <= y < m ->
    NotesTableProgress a d m n t 0 0 ->
    -1 <= Znth (((t-1)*m+x)*m+y) d 0 <= 19600.
Proof.
  intros a d m n t x y Hm Hn Ht Hx Hy Hprogress.
  unfold NotesTableProgress in Hprogress.
  specialize (Hprogress (t-1) x y ltac:(lia) Hx Hy ltac:(left; lia)).
  destruct Hprogress as [_ [Hlower Hupper]].
  split; [exact Hlower | lia].
Qed.
Lemma notes_table_entry_bounds__bounds_final :
  forall a d m n t x y,
  NotesTableProgress a d m n t 0 0 ->
  2 <= m <= 50 -> 2 <= n <= 50 ->
  1 <= t <= m+n-2 -> 0 <= x < m -> 0 <= y < m ->
  -1 <= Znth (((t-1)*m+x)*m+y) d 0 <= 19600.
Proof.
  intros a d m n t x y Htable Hm Hn Ht Hx Hy.
  specialize (Htable (t-1) x y ltac:(lia) Hx Hy ltac:(left; lia)).
  destruct Htable as [_ Hbounds]. lia.
Qed.
Lemma notes_flat_index_injective__table_progress :
  forall m s x y t r1 r2,
  0 < m -> 0 <= x < m -> 0 <= y < m ->
  0 <= r1 < m -> 0 <= r2 < m ->
  (s*m+x)*m+y = (t*m+r1)*m+r2 ->
  s=t /\ x=r1 /\ y=r2.
Proof.
  intros m s x y t r1 r2 Hm Hx Hy Hr1 Hr2 Heq.
  assert (Hpair : s*m+x = t*m+r1).
  { destruct (Z_lt_ge_dec (s*m+x) (t*m+r1));
    [assert ((s*m+x+1)*m <= (t*m+r1)*m) by nia | idtac];
    destruct (Z_lt_ge_dec (t*m+r1) (s*m+x)); nia. }
  assert (Hs : s=t).
  { destruct (Z_lt_ge_dec s t); [assert ((s+1)*m <= t*m) by nia | idtac];
    destruct (Z_lt_ge_dec t s); nia. }
  subst t. repeat split; nia.
Qed.

Lemma notes_progress_initial_sized__initial_runtime : forall a d m n,
  2 <= m <= 50 -> 2 <= n <= 50 -> Zlength d = (m+n-1)*m*m ->
  (forall k, 0 <= k < (m+n-1)*m*m -> Znth k d 0 = -1) ->
  Znth 0 a 0 = 0 ->
  NotesTableProgress a (replace_Znth 0 0 d) m n 1 0 0.
Proof.
  intros a d m n Hm Hn Hl Hd Ha s x y Hs Hx Hy Hdone.
  assert (s = 0) by lia; subst s.
  replace ((0*m+x)*m+y) with (x*m+y) by ring.
  assert (Hidx : 0 <= x*m+y < (m+n-1)*m*m).
  { clear - Hm Hn Hx Hy. nia. }
  destruct (Z.eq_dec x 0) as [->|Hxx];
    [destruct (Z.eq_dec y 0) as [->|Hyy]|].
  - replace (0*m+0) with 0 by ring.
    rewrite Znth_replace_Znth_Same by lia.
    split; [pose proof (notes_zero_cell__initial_layer a m n 0 0 ltac:(lia) ltac:(lia) Ha) as Hcell; simpl in Hcell; exact Hcell|lia].
  - rewrite Znth_replace_Znth_Diff by lia. rewrite Hd by lia.
    split; [|lia].
    pose proof (notes_zero_cell__initial_layer a m n 0 y ltac:(lia) ltac:(lia) Ha) as Hcell.
    destruct (Z.eq_dec 0 0); [|contradiction].
    destruct (Z.eq_dec y 0); [contradiction|exact Hcell].
  - assert (x*m+y <> 0) by (clear - Hm Hx Hy Hxx; nia).
    rewrite Znth_replace_Znth_Diff by lia. rewrite Hd by lia.
    split; [|lia].
    pose proof (notes_zero_cell__initial_layer a m n x y ltac:(lia) ltac:(lia) Ha) as Hcell.
    destruct (Z.eq_dec x 0); [contradiction|exact Hcell].
Qed.
Lemma notes_flat_index_bound_sized__table_runtime : forall m n s x y,
  2 <= m <= 50 -> 2 <= n <= 50 ->
  0 <= s <= m+n-2 -> 0 <= x < m -> 0 <= y < m ->
  0 <= (s*m+x)*m+y < (m+n-1)*m*m.
Proof.
  intros m n s x y Hm Hn Hs Hx Hy.
  assert (Hsm : 0 <= s*m <= (m+n-2)*m) by nia.
  assert (Hrow : 0 <= s*m+x < (m+n-1)*m) by nia.
  assert (Hmul : 0 <= (s*m+x)*m <= ((m+n-1)*m-1)*m) by nia.
  split; nia.
Qed.
Lemma notes_progress_store_sized__table_runtime : forall a d m n t r1 r2 v,
  2 <= m <= 50 -> 2 <= n <= 50 ->
  0 <= t <= m+n-2 -> 0 <= r1 < m -> 0 <= r2 < m ->
  Zlength d = (m+n-1)*m*m ->
  NotesTableProgress a d m n t r1 r2 ->
  NotesCell a m n t r1 r2 v -> -1 <= v <= 200*t ->
  NotesTableProgress a (replace_Znth ((t*m+r1)*m+r2) v d)
    m n t r1 (r2+1).
Proof.
  intros a d m n t r1 r2 v Hm Hn Ht Hr1 Hr2 Hlen Hp Hcell Hv.
  unfold NotesTableProgress in *.
  intros s x y Hs Hx Hy Hregion.
  pose proof (notes_flat_index_bound_sized__table_runtime m n t r1 r2 Hm Hn Ht Hr1 Hr2) as Hidx.
  pose proof (notes_flat_index_bound_sized__table_runtime m n s x y Hm Hn Hs Hx Hy) as Hquery.
  destruct (Z.eq_dec s t) as [Est|Est];
  destruct (Z.eq_dec x r1) as [Ex|Ex];
  destruct (Z.eq_dec y r2) as [Ey|Ey].
  all: try solve [subst s x y; rewrite Znth_replace_Znth_Same by lia; split; assumption].
  all: assert (Hneq : (t*m+r1)*m+r2 <> (s*m+x)*m+y)
      by (intro Heq; pose proof (notes_flat_index_injective__table_progress
          m s x y t r1 r2 ltac:(lia) Hx Hy Hr1 Hr2 (eq_sym Heq)); tauto).
  all: rewrite Znth_replace_Znth_Diff by lia.
  all: apply Hp; try assumption; lia.
Qed.
Lemma notes_flat_capacity__capacity_entry : forall m n s x y : Z,
  2 <= m -> 2 <= n -> 0 <= s <= m+n-2 ->
  0 <= x < m -> 0 <= y < m ->
  0 <= (s*m+x)*m+y < (m+n-1)*m*m.
Proof.
  intros m n s x y Hm Hn Hs Hx Hy.
  assert (Hrow : 0 <= s*m+x < (m+n-1)*m) by nia.
  assert (Hblock : (s*m+x+1)*m <= ((m+n-1)*m)*m).
  { apply Z.mul_le_mono_nonneg_r; lia. }
  assert (Hpos : 0 <= (s*m+x)*m) by (apply Z.mul_nonneg_nonneg; lia).
  nia.
Qed.
