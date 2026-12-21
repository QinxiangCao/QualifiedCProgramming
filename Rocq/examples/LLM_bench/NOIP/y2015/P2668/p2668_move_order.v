From Stdlib Require Import ZArith List Lia Bool.
Require Import SimpleC.EE.LLM_bench.NOIP.y2015.P2668.p2668_lib.
Import ListNotations.
Open Scope Z_scope.

Definition subtract_move (cards move : list Z) : list Z :=
  map (fun amount => fst amount - snd amount) (combine cards move).

Lemma subtract_move_length cards move :
  length cards = length move ->
  length (subtract_move cards move) = length cards.
Proof.
  intro Hlen. unfold subtract_move.
  rewrite length_map, length_combine, <- Hlen, Nat.min_id. reflexivity.
Qed.

Lemma subtract_move_lookup cards move index :
  length cards = length move ->
  0 <= index < Z.of_nat (length cards) ->
  card (subtract_move cards move) index = card cards index - card move index.
Proof.
  intros Hlen Hindex.
  unfold card, subtract_move.
  assert (Hbounded : (Z.to_nat index < length cards)%nat) by lia.
  rewrite (map_nth (fun amount : Z * Z => fst amount - snd amount)
                   (combine cards move) (0, 0)) by (rewrite length_combine, <- Hlen, Nat.min_id; exact Hbounded).
  rewrite combine_nth by exact Hlen. reflexivity.
Qed.

(* When two moves have both been dealt from the hand, they can be swapped. *)
Lemma swap_consecutive_removals cards first middle second leftover :
  length cards = 15%nat ->
  removes cards first middle ->
  removes middle second leftover ->
  removes cards second (subtract_move cards second) /\
  removes (subtract_move cards second) first leftover.
Proof.
  intros Hcards [Hmid [Hfirst HremoveFirst]] [Hleft [Hsecond HremoveSecond]].
  assert (Hsame : length cards = length second) by congruence.
  assert (Hsub : length (subtract_move cards second) = 15%nat) by
    (rewrite subtract_move_length by assumption; exact Hcards).
  split; [split; [exact Hsub|split; [exact Hsecond|]]|
          split; [exact Hleft|split; [exact Hfirst|]]];
    intros index Hindex;
    specialize (HremoveFirst index Hindex);
    specialize (HremoveSecond index Hindex);
    pose proof (subtract_move_lookup cards second index Hsame) as Hlookup;
    rewrite Hcards in Hlookup;
    specialize (Hlookup Hindex);
    rewrite Hlookup; lia.
Qed.

Lemma finish_can_start_with_pivot_move cards turns pivot :
  finishes cards turns ->
  length cards = 15%nat ->
  0 <= pivot < 15 ->
  0 < card cards pivot ->
  exists move remaining next_turns,
    turns = S next_turns /\
    legal move /\
    removes cards move remaining /\
    0 < card move pivot /\
    finishes remaining next_turns.
Proof.
  intros Hplay. induction Hplay as [| hand first middle count Hlegal Hremove Hfinish IH].
  - intros _ _ Hcard.
    unfold card in Hcard. rewrite nth_repeat in Hcard. lia.
  - intros Hhand Hpivot Hcard.
    pose proof Hremove as Hdetails.
    destruct Hdetails as [Hmiddle [_ Hamounts]].
    specialize (Hamounts pivot Hpivot) as [Htake Hremaining].
    destruct (Z_lt_ge_dec 0 (card first pivot)) as [Htouch|Hmiss].
    + exists first, middle, count. split; [reflexivity|]. split; [exact Hlegal|]. split; [exact Hremove|]. split; [exact Htouch|exact Hfinish].
    + assert (Hpositive : 0 < card middle pivot) by lia.
      destruct (IH Hmiddle Hpivot Hpositive)
        as [second [tail [tail_turns [Hcount [Hlegal2 [Hremove2 [Htouch Htail]]]]]]].
      destruct (swap_consecutive_removals hand first middle second tail Hhand Hremove Hremove2)
        as [Htake2 Htake1].
      exists second, (subtract_move hand second), count.
      split; [reflexivity|]. split; [exact Hlegal2|]. split; [exact Htake2|].
      split; [exact Htouch|].
      rewrite Hcount. exact (played _ first tail tail_turns Hlegal Htake1 Htail).
Qed.



(* An optimal play of a nonempty hand can start with a pivot move, and
   its remaining play must itself be optimal. *)
Lemma optimal_pivot_move cards answer pivot :
  length cards = 15%nat ->
  0 <= pivot < 15 ->
  0 < card cards pivot ->
  minimum cards answer ->
  exists move remaining,
    legal move /\
    removes cards move remaining /\
    0 < card move pivot /\
    minimum remaining (answer - 1).
Proof.
  intros Hlength Hrange Hpivot [turns [Hanswer [Hfinish Hoptimal]]].
  destruct (finish_can_start_with_pivot_move cards turns pivot Hfinish Hlength Hrange Hpivot)
    as [move [remaining [next [Hturns [Hlegal [Hremove [Htouch HfinishRest]]]]]]].
  exists move, remaining.
  split; [exact Hlegal|]. split; [exact Hremove|]. split; [exact Htouch|].
  exists next.
  split; [lia|]. split; [exact HfinishRest|].
  intros attempted Hattempted.
  pose proof (played cards move remaining attempted Hlegal Hremove Hattempted) as Hfull.
  specialize (Hoptimal _ Hfull).
  lia.
Qed.

Print Assumptions optimal_pivot_move.



From Stdlib Require Import Classical_Prop Arith.Wf_nat.

Lemma minimum_exists_from_finished_play cards turns :
  finishes cards turns -> exists best, minimum cards best.
Proof.
  induction turns as [turns IH] using lt_wf_ind.
  intro Hfin.
  destruct (classic (exists fewer : nat, (fewer < turns)%nat /\ finishes cards fewer))
    as [[fewer [Hfewer Hfinish]]|Hshortest].
  - exact (IH fewer Hfewer Hfinish).
  - exists (Z.of_nat turns), turns. split; [reflexivity|].
    split; [exact Hfin|]. intros other Hother.
    destruct (Nat.le_gt_cases turns other) as [Hle|Hlt]; [exact Hle|].
    exfalso. apply Hshortest. exists other. auto.
Qed.

Lemma reachable_legal_candidate cards lo hi q a b w result :
  legal (move_mask lo hi q a b w) ->
  candidate cards lo hi q a b w result ->
  result <> 24 ->
  answer_reachable cards result.
Proof.
  intros Hlegal [[remaining [Hlength [Hsubtract [value [Hvalue Hresult]]]]]|[_ Hfailure]]
    Hvalid.
  - destruct Hvalue as [turns [Hturns [Hfinish Hshortest]]].
    assert (Hremove : removes cards (move_mask lo hi q a b w) remaining).
    {
      split; [exact Hlength|]. split; [apply move_mask_length|].
      intros index Hindex. rewrite move_mask_card by exact Hindex.
      exact (Hsubtract index Hindex).
    }
    exists (S turns). split; [lia|].
    exact (played cards (move_mask lo hi q a b w) remaining turns Hlegal Hremove Hfinish).
  - contradiction.
Qed.

Lemma reachable_best_with_pivot_lower_bound cards pivot best :
  length cards = 15%nat ->
  0 <= pivot < 15 ->
  0 < card cards pivot ->
  answer_reachable cards best ->
  (forall move remaining tail_best,
    legal move ->
    removes cards move remaining ->
    0 < card move pivot ->
    minimum remaining tail_best ->
    best <= 1 + tail_best) ->
  minimum cards best.
Proof.
  intros Hlength Hrange Hpivot [chosen [Hbest Hchosen]] Hlower.
  exists chosen. split; [exact Hbest|]. split; [exact Hchosen|].
  intros compared Hcompared.
  destruct (finish_can_start_with_pivot_move cards compared pivot Hcompared Hlength Hrange Hpivot)
    as [move [remaining [next [Hcompared_eq [Hlegal [Htake [Htouch Hfinish]]]]]]].
  destruct (minimum_exists_from_finished_play remaining next Hfinish) as [tail_best Htail_best].
  specialize (Hlower move remaining tail_best Hlegal Htake Htouch Htail_best).
  destruct Htail_best as [turns [Htail_eq [_ Htail_lower]]].
  specialize (Htail_lower next Hfinish).
  lia.
Qed.

Print Assumptions reachable_best_with_pivot_lower_bound.


Lemma scanned_move_is_legal pivot lo hi q a b w :
  0 <= pivot < 15 ->
  scanned_candidate (phase_triples pivot 13 0 1) lo hi q a b w ->
  legal (move_mask lo hi q a b w).
Proof.
  intros Hpivot Hscanned. cbn in Hscanned.
  destruct Hscanned as [Hgroup|[Hrocket|[Hrun|[Htriple|Hquad]]]].
  - unfold singleton_group in Hgroup.
    destruct Hgroup as [Hlo [Hhi [Ha [Hb [Hw [Hq Hj]]]]]].
    subst lo hi a b w. left. exists pivot, q.
    split; [exact Hpivot|]. split; [exact Hq|]. split; [exact Hj|].
    apply move_mask_shaped.
  - unfold rocket in Hrocket.
    destruct Hrocket as [_ [Hlo [Hhi [Hq [Ha [Hb Hw]]]]]].
    subst lo hi q a b w. right; left. apply move_mask_shaped.
  - unfold straight_candidate, straight in Hrun.
    destruct Hrun as [Ha [Hb [Hw [Hq0 [Hq1 [Hlo [Hrange [Hhi Hrun]]]]]]]].
    subst a b w. right; right; left. exists lo, hi, q.
    split; [lia|]. split; [exact Hhi|]. split; [lia|].
    split; [exact Hrun|]. apply move_mask_shaped.
  - destruct Htriple as [Htriple _].
    unfold triple_wing in Htriple.
    destruct Htriple as (Hhi & Hq & Hb & Hl & Hh & Ha0 & Ha1 & Hdifferent & Hw0 & Hw1 & Hpair).
    subst hi q b. right; right; right; left. exists lo, a, w.
    split; [lia|]. split; [lia|]. split; [exact Hdifferent|].
    split; [lia|]. split; [exact Hpair|]. apply move_mask_shaped.
  - destruct Hquad as [Hquad _].
    unfold four_two_wings in Hquad.
    destruct Hquad as (Hhi & Hq & Hl & Hh & Ha0 & Hab & Hb1 & Ha & Hb & Hw0 & Hw1 & Hpair).
    subst hi q. right; right; right; right. exists lo, a, b, w.
    split; [lia|]. split; [lia|]. split; [exact Hb1|].
    split; [exact Ha|]. split; [exact Hb|].
    split; [lia|]. split; [exact Hpair|]. apply move_mask_shaped.
Qed.

Lemma shaped_positive_touches_pivot move pivot lo hi q a b w :
  shaped move lo hi q a b w ->
  0 <= pivot < 15 ->
  0 < card move pivot ->
  pivot_touch pivot lo hi q a b w.
Proof.
  intros [_ Hshape] Hrange Hpositive.
  unfold pivot_touch.
  destruct (Z.eq_dec pivot a) as [Ha|Ha]; [tauto|].
  destruct (Z.eq_dec pivot b) as [Hb|Hb]; [tauto|].
  destruct ((lo <=? pivot) && (pivot <=? hi)) eqn:Hinside.
  - apply andb_true_iff in Hinside as [Hl Hr].
    apply Z.leb_le in Hl, Hr. tauto.
  - rewrite Hshape in Hpositive by exact Hrange.
    apply Z.eqb_neq in Ha, Hb.
    rewrite Hinside, Ha, Hb in Hpositive. lia.
Qed.



Lemma shaped_single_rank_hits_only_group move pivot rank q :
  0 <= pivot < 15 ->
  shaped move rank rank q (-1) (-1) 0 ->
  0 < card move pivot ->
  rank = pivot.
Proof.
  intros Hrange Hshape Hpositive.
  pose proof (shaped_positive_touches_pivot move pivot rank rank q (-1) (-1) 0
    Hshape Hrange Hpositive) as Htouch.
  unfold pivot_touch in Htouch. lia.
Qed.

Lemma all_legal_pivot_moves_scanned cards move remaining pivot :
  hand cards ->
  0 <= pivot < 15 ->
  prefix_count cards pivot = 0 ->
  removes cards move remaining ->
  legal move ->
  0 < card move pivot ->
  exists lo hi count a b width,
    shaped move lo hi count a b width /\
    pivot_touch pivot lo hi count a b width /\
    scanned_candidate (phase_triples pivot 13 0 1) lo hi count a b width.
Proof.
  intros Hhand Hrange Hzero Hremove Hlegal Hpositive.
  unfold legal in Hlegal.
  destruct Hlegal as [[rank [qty (Hr & Hq & Hjoker & Hshape)]]|
      [Hrocket|[[lo [hi [qty (Hlo & Hhi & Hcount & Hrun & Hshape)]]]|
          [[rank [a [width (Hrank & Ha & Hneq & Hw & Hpair & Hshape)]]]|
           [rank [a [b [width (Hrank & Hab & Hb & Hneq1 & Hneq2 & Hw & Hpair & Hshape)]]]]]]]].
  - pose proof (shaped_single_rank_hits_only_group move pivot rank qty Hrange Hshape Hpositive) as ->.
    exists pivot, pivot, qty, (-1), (-1), 0.
    split; [exact Hshape|]. split; [unfold pivot_touch; lia|].
    cbn. left. unfold singleton_group. intuition lia.
  - assert (Hpivot : pivot = 13).
    {
      pose proof (shaped_positive_touches_pivot move pivot 13 14 1 (-1) (-1) 0
        Hrocket Hrange Hpositive) as Htouch.
      unfold pivot_touch in Htouch.
      destruct (Z.eq_dec pivot 13) as [Heq|Hneq]; [exact Heq|].
      assert (pivot = 14) by lia. subst pivot.
      assert (Hzero13 : card cards 13 = 0).
      {
        exact (prefix_count_zero_cards_nat cards Hhand 14%nat Hzero 13
                 (ltac:(lia)) (ltac:(lia))).
      }
      destruct Hremove as [_ [_ Htake]].
      specialize (Htake 13 (ltac:(lia))) as [Hbounds _].
      destruct Hrocket as [_ Hrocket].
      specialize (Hrocket 13 (ltac:(lia))).
      change (card move 13 = 1) in Hrocket. lia.
    }
    subst pivot.
    exists 13, 14, 1, (-1), (-1), 0.
    split; [exact Hrocket|]. split; [unfold pivot_touch; lia|].
    cbn. right; left. unfold rocket. repeat split; reflexivity.
  - exists lo, hi, qty, (-1), (-1), 0.
    split; [exact Hshape|]. split.
    + eapply shaped_positive_touches_pivot; eassumption.
    + cbn. right; right; left. unfold straight_candidate, straight.
      intuition lia.
  - exists rank, rank, 3, a, (-1), width.
    split; [exact Hshape|]. split.
    + eapply shaped_positive_touches_pivot; eassumption.
    + cbn. right; right; right; left.
      unfold triple_wing. intuition lia.
  - exists rank, rank, 4, a, b, width.
    split; [exact Hshape|]. split.
    + eapply shaped_positive_touches_pivot; eassumption.
    + cbn. right; right; right; right.
      unfold four_two_wings. intuition lia.
Qed.




Lemma best_after_last_rank_is_minimum cards pivot best :
  hand cards ->
  best_after_triple_prefix cards pivot best 13 0 1 ->
  minimum cards best.
Proof.
  intros Hhand Hscan.
  unfold best_after_triple_prefix, best_ok in Hscan.
  destruct Hscan as (Hnonempty & Hp0 & Hp1 & Hzero & Hpivot &
                    Hbest0 & Hbest1 & HbestTotal & Hattained & Hminimal).
  assert (HpivotRange : 0 <= pivot < 15) by lia.
  assert (Hlength : length cards = 15%nat) by (destruct Hhand; assumption).
  eapply reachable_best_with_pivot_lower_bound; [exact Hlength|exact HpivotRange|exact Hpivot| | ].
  - destruct (Z.eq_dec best (prefix_count cards 15)) as [->|Hneq].
    + exact (answer_reachable_by_singles cards Hhand).
    + destruct (Hattained (ltac:(lia))) as (lo & hi & q & a & b & w & Hcandidate & _ & Hmarked).
      eapply reachable_legal_candidate; [eapply scanned_move_is_legal; eassumption|exact Hcandidate|lia].
  - intros move remaining tail_best Hlegal Hremove Htouch Htail.
    destruct (all_legal_pivot_moves_scanned cards move remaining pivot
       Hhand HpivotRange Hzero Hremove Hlegal Htouch)
       as (lo & hi & q & a & b & w & Hshape & Hmarked & Hscanned).
    pose proof (shape_unique move (move_mask lo hi q a b w) lo hi q a b w
      Hshape (move_mask_shaped lo hi q a b w)) as Hmask.
    assert (Hcandidate : candidate cards lo hi q a b w (1 + tail_best)).
    {
      left. exists remaining.
      destruct Hremove as [Hlen [_ Hsub]].
      split; [exact Hlen|]. split.
      - intros i Hi. specialize (Hsub i Hi).
        rewrite Hmask, move_mask_card in Hsub by exact Hi. exact Hsub.
      - exists tail_best. auto.
    }
    destruct (Z.eq_dec (1 + tail_best) 24) as [Heq|Hnot_sentinel]; [lia|].
    exact (Hminimal lo hi q a b w (1 + tail_best) Hcandidate Hmarked Hscanned Hnot_sentinel).
Qed.

Print Assumptions best_after_last_rank_is_minimum.
