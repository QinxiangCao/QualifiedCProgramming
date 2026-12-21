From Stdlib Require Export ZArith List Lia Sorting.Sorted.
From AUXLib Require Export ListLib.
From MaxMinLib Require Export MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* Vertex a's descendants, including a itself, form a half-open preorder interval. *)
Definition InSubtree (ends : list Z) (a v : Z) : Prop :=
  a <= v < Znth a ends 0.

(* Every vertex has an ancestor at each shallower depth. A descendant's
   interval is contained in its ancestor's interval. *)
Definition PreorderTree (ds ends : list Z) (n : Z) : Prop :=
  (forall a v, 0 <= a < v -> v < n -> InSubtree ends a v ->
    Znth a ds 0 < Znth v ds 0 /\ Znth v ends 0 <= Znth a ends 0) /\
  (forall v d, 0 <= v < n -> 0 <= d < Znth v ds 0 ->
    exists a, 0 <= a < v /\ Znth a ds 0 = d /\ InSubtree ends a v).

(* Vertex v lies outside the subtrees removed in rounds [1, limit). *)
Definition Uncovered (ends cuts : list Z) (limit v : Z) : Prop :=
  forall d, 1 <= d < limit -> ~ InSubtree ends (Znth d cuts 0) v.

(* A frontier plan lists cuts in time order. Its vertices have distinct
   depths and disjoint subtrees, outside the subtrees already removed. *)
Definition FutureCuts (ds ends cuts : list Z) (n level : Z)
    (plan : list Z) : Prop :=
  Forall (fun v => 1 <= v < n /\ level <= Znth v ds 0 /\
                    Uncovered ends cuts level v) plan /\
  StronglySorted (fun u v => Znth u ds 0 < Znth v ds 0 /\
                              ~ InSubtree ends u v /\ ~ InSubtree ends v u) plan.

(* Frontier cuts act on disjoint subtrees, so the total saved is their sum. *)
Definition Saved (ends : list Z) (plan : list Z) : Z :=
  AUXLib.ListLib.sum (map (fun v => Znth v ends 0 - v) plan).

(* The prefix search considers the empty plan and all plans whose first cut
   is at the current level and in the examined preorder index prefix. *)
Definition BestPrefix (ds ends cuts : list Z) (n level limit answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun plan => FutureCuts ds ends cuts n level plan /\
      (plan = [] \/ exists v rest, plan = v :: rest /\
                                 Znth v ds 0 = level /\ v < limit))
    (Saved ends) answer.

(* Optimum additional savings over future frontier plans, including skips. *)
Definition BestFuture (ds ends cuts : list Z) (n level answer : Z) : Prop :=
  max_value_of_subset Z.le (FutureCuts ds ends cuts n level) (Saved ends) answer.

(* The optimum infected count over legal frontier schedules. Each cut is
   made at the target's depth, and the root is already infected. *)
Definition MinimumInfectedCount (ds ends : list Z) (n answer : Z) : Prop :=
  min_value_of_subset Z.le (FutureCuts ds ends [] n 1)
    (fun plan => n - Saved ends plan) answer.


Lemma membership_of_vertex_interval__frontier_exit : forall ends v i,
  0 <= v -> v <= Znth v ends 0 ->
  In i (seq (Z.to_nat v) (Z.to_nat (Znth v ends 0 - v))) <->
  v <= Z.of_nat i < Znth v ends 0.
Proof.
  intros ends v i Hv He.
  rewrite in_seq.
  pose proof (Z2Nat.id v Hv).
  pose proof (Z2Nat.id (Znth v ends 0 - v) ltac:(lia)).
  lia.
Qed.
Lemma disjoint_intervals_fit__frontier_exit : forall ds ends a plan,
  0 <= a <= Znth a ends 0 ->
  Forall (fun v => 0 <= v /\ a <= v < Znth v ends 0 /\
                    Znth v ends 0 <= Znth a ends 0) plan ->
  StronglySorted (fun u v => Znth u ds 0 < Znth v ds 0 /\
                       ~ InSubtree ends u v /\ ~ InSubtree ends v u) plan ->
  Saved ends plan <= Znth a ends 0 - a.
Proof.
  intros ds ends a plan Ha Hbound Hsorted.
  set (points := fun v => seq (Z.to_nat v) (Z.to_nat (Znth v ends 0 - v))).
  assert (Hnodup : NoDup (flat_map points plan)).
  {
    induction Hsorted as [|v rest Hsort IH Hpair].
    - constructor.
    - inversion Hbound as [|? ? Hv Hrest]; subst.
      simpl. apply NoDup_app.
      + apply seq_NoDup.
      + exact (IH Hrest).
      + intros i Hi Hin.
        apply in_flat_map in Hin as [w [Hw Hiw]].
        rewrite Forall_forall in Hrest, Hpair.
        specialize (Hrest w Hw); specialize (Hpair w Hw).
        apply membership_of_vertex_interval__frontier_exit in Hi; try lia.
        apply membership_of_vertex_interval__frontier_exit in Hiw; try lia.
        unfold InSubtree in Hpair. lia.
  }
  assert (Hlength : Z.of_nat (length (flat_map points plan)) = Saved ends plan).
  {
    clear Hsorted Hnodup.
    induction Hbound as [|v rest Hv Hrest IH]; [reflexivity|].
    change (Z.of_nat (length (points v ++ flat_map points rest)) =
      Znth v ends 0 - v + Saved ends rest).
    rewrite length_app, Nat2Z.inj_add, IH.
    unfold points. rewrite length_seq, Z2Nat.id by lia. reflexivity.
  }
  assert (Hincl : incl (flat_map points plan) (points a)).
  {
    intros i Hi. apply in_flat_map in Hi as [v [Hv Hi]].
    rewrite Forall_forall in Hbound.
    specialize (Hbound v Hv).
    apply membership_of_vertex_interval__frontier_exit in Hi; try lia.
    apply membership_of_vertex_interval__frontier_exit; lia.
  }
  pose proof (NoDup_incl_length Hnodup Hincl) as Hfit.
  change (length (flat_map points plan) <=
    length (seq (Z.to_nat a) (Z.to_nat (Znth a ends 0 - a)%Z)))%nat in Hfit.
  rewrite length_seq in Hfit.
  rewrite <- Hlength, <- (Z2Nat.id (Znth a ends 0 - a)) by lia.
  now apply Nat2Z.inj_le.
Qed.
Lemma filter_preserves_sorted__frontier_exit : forall (R : Z -> Z -> Prop) f xs,
  StronglySorted R xs -> StronglySorted R (filter f xs).
Proof.
  intros R f xs H.
  induction H as [|v rest Hrest IH Hpair]; [constructor|].
  simpl. destruct (f v); [|assumption].
  constructor; [assumption|].
  apply Forall_forall. intros w Hw.
  apply filter_In in Hw as [Hw _].
  exact (proj1 (Forall_forall _ _) Hpair w Hw).
Qed.
Lemma saved_filter_partition__frontier_exit : forall ends f xs,
  Saved ends xs =
    Saved ends (filter f xs) +
    Saved ends (filter (fun x => negb (f x)) xs).
Proof.
  intros ends f xs. induction xs as [|v rest IH]; [reflexivity|].
  change (Znth v ends 0 - v + Saved ends rest =
    Saved ends (filter f (v :: rest)) +
    Saved ends (filter (fun x => negb (f x)) (v :: rest))).
  change (Znth v ends 0 - v + Saved ends rest =
    Saved ends (if f v then v :: filter f rest else filter f rest) +
    Saved ends (if negb (f v) then v :: filter (fun x => negb (f x)) rest
                else filter (fun x => negb (f x)) rest)).
  destruct (f v).
  - change (Znth v ends 0 - v + Saved ends rest =
      (Znth v ends 0 - v + Saved ends (filter f rest)) +
      Saved ends (filter (fun x => negb (f x)) rest)).
    lia.
  - change (Znth v ends 0 - v + Saved ends rest =
      Saved ends (filter f rest) +
      (Znth v ends 0 - v + Saved ends (filter (fun x => negb (f x)) rest))).
    lia.
Qed.
Lemma covered_plan_dominance__frontier_exit : forall ds ends cuts n level v rest,
  1 <= level ->
  (forall i, 0 <= i < n -> i < Znth i ends 0) ->
  (forall j, 1 <= j < level ->
    1 <= Znth j cuts 0 < n /\ Znth (Znth j cuts 0) ds 0 = j) ->
  PreorderTree ds ends n ->
  FutureCuts ds ends cuts n level (v :: rest) ->
  level < Znth v ds 0 ->
  exists a tail,
    1 <= a < n /\ Znth a ds 0 = level /\
    FutureCuts ds ends cuts n level (a :: tail) /\
    Saved ends (v :: rest) <= Saved ends (a :: tail).
Proof.
  intros ds ends cuts n level v rest Hlevel Hend Hcut [Hnest Hanc]
    [Hvalid Hsort] Hdeep.
  pose proof Hvalid as Hv. apply Forall_inv in Hv.
  destruct Hv as [Hv [Hvd Hvu]].
  destruct (Hanc v level ltac:(lia) ltac:(lia)) as [a [Ha [Had Hav]]].
  assert (Ha1 : 1 <= a < n).
  {
    destruct (Hanc a 0 ltac:(lia) ltac:(lia)) as [root [Hroot _]].
    lia.
  }
  assert (Hau : Uncovered ends cuts level a).
  {
    intros d Hd Hcover. apply (Hvu d Hd).
    destruct (Hcut d Hd) as [Hcb Hcd].
    set (c := Znth d cuts 0) in *.
    unfold InSubtree in Hcover, Hav |- *.
    assert (c < a) by (destruct (Z.eq_dec c a) as [->|]; lia).
    destruct (Hnest c a ltac:(lia) ltac:(lia) Hcover).
    lia.
  }
  set (outside := fun x : Z => orb (x <? a) (Znth a ends 0 <=? x)).
  set (kept := filter outside (v :: rest)).
  exists a, kept. split; [exact Ha1|]. split; [exact Had|]. split.
  - split.
    + constructor; [repeat split; auto; lia|].
      rewrite Forall_forall in *. intros w Hw.
      apply filter_In in Hw. apply Hvalid, Hw.
    + constructor.
      * unfold kept. apply filter_preserves_sorted__frontier_exit, Hsort.
      * apply Forall_forall. intros w Hw.
        apply filter_In in Hw as [Hw Hout].
        pose proof (proj1 (Forall_forall _ _) Hvalid w Hw) as [Hwb [Hwd Hwu]].
        assert (Hdeeper : level < Znth w ds 0).
        {
          destruct Hw as [<-|Hw]; [assumption|].
          inversion Hsort as [|? ? ? Hpair]; subst.
          destruct (proj1 (Forall_forall _ _) Hpair w Hw) as [Hbefore _].
          exact (Z.lt_trans _ _ _ Hdeep Hbefore).
        }
        split; [now rewrite Had|]. split.
        -- intro Hsub. unfold InSubtree in Hsub.
           unfold outside in Hout.
           apply Bool.orb_true_iff in Hout as [Hout|Hout].
           ++ apply Z.ltb_lt in Hout. lia.
           ++ apply Z.leb_le in Hout. lia.
        -- intro Hsub. pose proof Hsub as Hrange. unfold InSubtree in Hrange.
           assert (w <> a) by (intro Hw'; subst w; rewrite Had in Hdeeper; lia).
           destruct (Hnest w a ltac:(lia) ltac:(lia) Hsub) as [Hshallower _].
           rewrite Had in Hshallower.
           exact ((Z.lt_asymm _ _ Hshallower) Hdeeper).
  - pose proof (saved_filter_partition__frontier_exit ends outside (v :: rest)) as Hsum.
    change (Saved ends (v :: rest) <= Znth a ends 0 - a + Saved ends kept).
    apply (Z.le_trans _ (Saved ends kept +
                         Saved ends (filter (fun x => negb (outside x)) (v :: rest))));
      [fold kept in Hsum; lia|].
    assert (Hpack : Saved ends (filter (fun x => negb (outside x)) (v :: rest))
                    <= Znth a ends 0 - a).
    {
      apply (disjoint_intervals_fit__frontier_exit ds ends a).
      - specialize (Hend a ltac:(lia)). lia.
      - apply Forall_forall. intros w Hw.
        apply filter_In in Hw as [Hw Hout].
        pose proof (proj1 (Forall_forall _ _) Hvalid w Hw) as [Hwb _].
        unfold outside in Hout.
        apply Bool.negb_true_iff, Bool.orb_false_iff in Hout as [Hlo Hhi].
        apply Z.ltb_ge in Hlo. apply Z.leb_gt in Hhi.
        assert (Hin : InSubtree ends a w) by (unfold InSubtree; lia).
        assert (Hcap : Znth w ends 0 <= Znth a ends 0).
        {
          destruct (Z.eq_dec a w) as [->|]; [lia|].
          destruct (Hnest a w ltac:(lia) ltac:(lia) Hin). lia.
        }
        specialize (Hend w ltac:(lia)). repeat split; lia.
      - apply filter_preserves_sorted__frontier_exit, Hsort.
    }
    lia.
Qed.
Lemma best_prefix_is_best_future__frontier_exit : forall ds ends cuts n level limit best,
  1 <= level -> n <= limit ->
  (forall i, 0 <= i < n -> i < Znth i ends 0) ->
  (forall j, 1 <= j < level ->
    1 <= Znth j cuts 0 < n /\ Znth (Znth j cuts 0) ds 0 = j) ->
  PreorderTree ds ends n ->
  BestPrefix ds ends cuts n level limit best ->
  BestFuture ds ends cuts n level best.
Proof.
  intros ds ends cuts n level limit best Hlevel Hlimit Hend Hcuts Htree Hbest.
  unfold BestPrefix, max_value_of_subset, max_object_of_subset in Hbest.
  destruct Hbest as [attained [[Hattained Hupper] Hscore]].
  unfold BestFuture, max_value_of_subset, max_object_of_subset.
  exists attained. split; [split|assumption].
  - exact (proj1 Hattained).
  - intros plan Hplan.
    destruct plan as [|v rest].
    + apply Hupper. split; [assumption|now left].
    + assert (Hv := Forall_inv (proj1 Hplan)).
      destruct Hv as [Hv [Hd Hu]].
      destruct (Z.eq_dec (Znth v ds 0) level) as [Heq|Hneq].
      * apply Hupper. split; [assumption|right].
        exists v, rest. auto with zarith.
      * destruct (covered_plan_dominance__frontier_exit ds ends cuts n level v rest
          Hlevel Hend Hcuts Htree Hplan ltac:(lia)) as [a [tail [Ha [Had [Hnew Hscore']]]]].
        eapply Z.le_trans; [exact Hscore'|].
        apply Hupper. split; [assumption|right].
        exists a, tail. auto with zarith.
Qed.
Lemma restore_cut__branch_value : forall (cs : list Z) i v,
  replace_Znth i (Znth i cs 0) (replace_Znth i v cs) = cs.
Proof.
  intros cs i v. unfold replace_Znth, Znth.
  generalize (Z.to_nat i) as k.
  induction cs as [|x xs IH]; intros [|k]; simpl; auto.
  now rewrite IH.
Qed.
Lemma read_updated_cut__branch_value : forall (cs : list Z) i j v,
  0 <= i < Zlength cs -> 0 <= j < Zlength cs ->
  Znth j (replace_Znth i v cs) 0 = if Z.eq_dec j i then v else Znth j cs 0.
Proof.
  intros cs i j v Hi Hj.
  rewrite Zlength_correct in Hi, Hj.
  assert (Hsame : forall l a, (a < length l)%nat ->
    nth a (replace_nth a l v) 0 = v).
  {
    induction l as [|x xs IH]; intros [|a] H; cbn in *;
      try lia; try reflexivity. apply IH. lia.
  }
  assert (Hdiff : forall l a b, (a < length l)%nat ->
    (b < length l)%nat -> a <> b ->
    nth b (replace_nth a l v) 0 = nth b l 0).
  {
    induction l as [|x xs IH]; intros [|a] [|b] Ha Hb H; cbn in *;
      try lia; try reflexivity. apply IH; lia.
  }
  unfold Znth, replace_Znth.
  destruct (Z.eq_dec j i) as [->|Hneq].
  - apply Hsame. lia.
  - apply Hdiff; lia.
Qed.
Lemma uncovered_after_cut__branch_value : forall ends cs level v x,
  1 <= level < Zlength cs ->
  (Uncovered ends (replace_Znth level v cs) (level + 1) x <->
   Uncovered ends cs level x /\ ~ InSubtree ends v x).
Proof.
  unfold Uncovered. intros ends cs level v x Hlevel.
  split.
  - intro H; split.
    + intros d Hd. specialize (H d ltac:(lia)).
      rewrite read_updated_cut__branch_value in H by lia.
      destruct (Z.eq_dec d level); [lia|exact H].
    + specialize (H level ltac:(lia)).
      rewrite read_updated_cut__branch_value in H by lia.
      destruct (Z.eq_dec level level); [exact H|congruence].
  - intros [H Hcut] d Hd.
    rewrite read_updated_cut__branch_value by lia.
    destruct (Z.eq_dec d level); subst; [exact Hcut|apply H; lia].
Qed.
Lemma future_cons__branch_value : forall ds ends cs n level v tail,
  1 <= level < Zlength cs ->
  1 <= v < n -> Znth v ds 0 = level ->
  PreorderTree ds ends n -> Uncovered ends cs level v ->
  (FutureCuts ds ends cs n level (v :: tail) <->
   FutureCuts ds ends (replace_Znth level v cs) n (level + 1) tail).
Proof.
  intros ds ends cs n level v tail Hlevel Hv Hdepth [Htree _] Hclear.
  unfold FutureCuts. split.
  - intros [Hall Hsort].
    apply Forall_cons_iff in Hall as [_ Htail].
    apply StronglySorted_inv in Hsort as [Hsorted Hpair].
    split; [|exact Hsorted].
    apply Forall_forall. intros x Hx.
    apply Forall_forall with (x := x) in Htail, Hpair; auto.
    destruct Htail as [Hxrange [Hxdepth Hxclear]].
    destruct Hpair as [Hstrict [Houtside _]].
    repeat split; try lia.
    apply (proj2 (uncovered_after_cut__branch_value ends cs level v x Hlevel)).
    auto.
  - intros [Hall Hsort]. split.
    + constructor; [repeat split; try lia; exact Hclear|].
      apply Forall_forall. intros x Hx.
      apply Forall_forall with (x := x) in Hall; auto.
      destruct Hall as [Hxrange [Hxdepth Hxclear]].
      apply (proj1 (uncovered_after_cut__branch_value ends cs level v x Hlevel)) in Hxclear.
      repeat split; try lia; tauto.
    + constructor; [exact Hsort|].
      apply Forall_forall. intros x Hx.
      apply Forall_forall with (x := x) in Hall; auto.
      destruct Hall as [Hxrange [Hxdepth Hxclear]].
      apply (proj1 (uncovered_after_cut__branch_value ends cs level v x Hlevel)) in Hxclear.
      split; [lia|]. split; [tauto|].
      intro Hinside.
      assert (x <> v) by (intro Heq; subst x; lia).
      assert (x < v) by (unfold InSubtree in Hinside; lia).
      pose proof (Htree x v ltac:(lia) ltac:(lia) Hinside). lia.
Qed.
Lemma candidate_prefix_max__branch_value : forall ds ends cs n level v best next,
  1 <= level < Zlength cs ->
  1 <= v < n -> Znth v ds 0 = level ->
  PreorderTree ds ends n -> Uncovered ends cs level v ->
  BestPrefix ds ends cs n level v best ->
  BestFuture ds ends (replace_Znth level v cs) n (level + 1) next ->
  BestPrefix ds ends cs n level (v + 1) (Z.max best (Znth v ends 0 - v + next)).
Proof.
  intros ds ends cs n level v best next Hlevel Hv Hdepth Htree Hclear Hold Hnext.
  pose proof (future_cons__branch_value ds ends cs n level v) as Hcons.
  unfold BestPrefix, BestFuture, max_value_of_subset, max_object_of_subset in *.
  destruct Hold as [old [[Hold Hold_ge] Hold_eq]].
  destruct Hnext as [tail [[Htail Htail_ge] Htail_eq]].
  pose proof (Z.le_max_l best (Znth v ends 0 - v + next)) as Hmax_l.
  pose proof (Z.le_max_r best (Znth v ends 0 - v + next)) as Hmax_r.
  assert (Hupper : forall plan,
    FutureCuts ds ends cs n level plan ->
    (plan = [] \/ exists u rest, plan = u :: rest /\ Znth u ds 0 = level /\ u < v + 1) ->
    Saved ends plan <= Z.max best (Znth v ends 0 - v + next)).
  {
    intros plan Hvalid [Hempty | [u [rest [-> [Hudepth Hu]]]]].
    - pose proof (Hold_ge plan ltac:(split; auto)) as H.
      change (Saved ends plan <= Saved ends old) in H. lia.
    - destruct (Z.eq_dec u v) as [->|Hneq].
      + apply (proj1 (Hcons rest Hlevel Hv Hdepth Htree Hclear)) in Hvalid.
        pose proof (Htail_ge rest Hvalid) as H.
        change (Saved ends rest <= Saved ends tail) in H.
        change (Znth v ends 0 - v + Saved ends rest <=
          Z.max best (Znth v ends 0 - v + next)). lia.
      + pose proof (Hold_ge (u :: rest) ltac:(split; [exact Hvalid|right; exists u, rest; repeat split; try assumption; lia])) as H.
        change (Saved ends (u :: rest) <= Saved ends old) in H.
        lia.
  }
  destruct (Z_le_gt_dec best (Znth v ends 0 - v + next)) as [Hnew | Hkeep].
  - exists (v :: tail). split.
    + split.
      * split.
        -- apply (proj2 (Hcons tail Hlevel Hv Hdepth Htree Hclear)). exact Htail.
        -- right. exists v, tail. repeat split; auto; lia.
      * intros plan [Hvalid Hshape].
        specialize (Hupper _ Hvalid Hshape).
        rewrite Z.max_r in Hupper by lia.
        change (Saved ends plan <= Znth v ends 0 - v + Saved ends tail).
        lia.
    + rewrite Z.max_r by lia.
      change (Znth v ends 0 - v + Saved ends tail = Znth v ends 0 - v + next).
      lia.
  - exists old. split; [split|].
    + destruct Hold as [Hvalid [Hempty|[u [rest [-> [Hu Hidx]]]]]];
        split; try assumption; [left; exact Hempty|right; exists u, rest; repeat split; auto; lia].
    + intros plan [Hvalid Hshape]. specialize (Hupper _ Hvalid Hshape).
      rewrite Z.max_l in Hupper by lia.
      change (Saved ends plan <= Saved ends old). lia.
    + rewrite Z.max_l by lia. exact Hold_eq.
Qed.
Lemma best_prefix_skip__prefix_skip : forall ds ends cs n level vertex best,
  (Znth vertex ds 0 <> level \/ ~ Uncovered ends cs level vertex) ->
  BestPrefix ds ends cs n level vertex best ->
  BestPrefix ds ends cs n level (vertex + 1) best.
Proof.
  intros ds ends cs n level vertex best Hskip Hbest.
  unfold BestPrefix, max_value_of_subset, max_object_of_subset in *.
  destruct Hbest as [plan [[[Hfuture Hhead] Hupper] Hscore]].
  exists plan. split; [|exact Hscore]. split.
  - split; [exact Hfuture |].
    destruct Hhead as [-> | (v & rest & -> & Hdepth & Hindex)].
    + now left.
    + right. exists v, rest. repeat split; try assumption; lia.
  - intros candidate [Hvalid Hhead'].
    apply Hupper. split; [exact Hvalid |].
    destruct Hhead' as [-> | (v & rest & -> & Hdepth & Hindex)].
    + now left.
    + right. exists v, rest. repeat split; try assumption.
      destruct (Z.eq_dec v vertex) as [-> | Hneq]; [|lia].
      exfalso.
      destruct Hskip as [Hwrong | Hcovered]; [contradiction |].
      destruct Hvalid as [Hbounds _].
      pose proof (Forall_inv Hbounds) as (_ & _ & Hfree).
      contradiction.
Qed.
