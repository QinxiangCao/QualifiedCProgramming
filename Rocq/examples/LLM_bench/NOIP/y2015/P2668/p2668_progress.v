From Stdlib Require Import ZArith List Bool Lia.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Import p2668_lib.
Open Scope Z_scope.

Lemma start_rank_groups cards pivot :
  hand cards ->
  prefix_count cards 15 <> 0 ->
  0 <= pivot < 15 ->
  prefix_count cards pivot = 0 ->
  0 < card cards pivot ->
  best_after_rank_groups cards pivot (prefix_count cards 15) 1.
Proof.
  intros Hhand Hnonempty Hrange Hzero Hpositive.
  pose proof (prefix_count_nonneg cards 15 Hhand ltac:(lia)) as Hcount.
  pose proof (prefix_count_full cards Hhand) as Hfull.
  pose proof Hhand as [_ [_ [_ Hbound]]].
  unfold best_after_rank_groups, best_ok.
  repeat split; try assumption; try lia.
  - intros lo hi q a b w result _ _ [Hgroup Hqty] _.
    unfold singleton_group in Hgroup. cbn in Hqty. intuition lia.
Qed.

Lemma best_ok_same_scan cards pivot best before after :
  best_ok cards pivot best before ->
  (forall lo hi q a b w, pivot_touch pivot lo hi q a b w ->
     (scanned_candidate before lo hi q a b w <->
      scanned_candidate after lo hi q a b w)) ->
  best_ok cards pivot best after.
Proof.
  intros (Hnz & Hp0 & Hp1 & Hzero & Htouch & Hb0 & Hb1 & Hbound & Hattain & Hminimum)
    Hsame.
  unfold best_ok.
  repeat split; try assumption.
  - intro Hstrict.
    destruct (Hattain Hstrict) as (lo & hi & q & a & b & w & Hcandidate & Hhit & Hseen).
    exists lo, hi, q, a, b, w. split; [exact Hcandidate|].
    split; [exact Hhit|]. apply (Hsame _ _ _ _ _ _ Hhit). exact Hseen.
  - intros lo hi q a b w result Hcandidate Hhit Hseen Hvalid.
    apply (Hminimum lo hi q a b w result Hcandidate Hhit); [|exact Hvalid].
    apply (Hsame _ _ _ _ _ _ Hhit). exact Hseen.
Qed.

Lemma best_ok_consider_move cards pivot best before after first last count a b width result :
  best_ok cards pivot best before ->
  (forall lo hi q x y w, pivot_touch pivot lo hi q x y w ->
     scanned_candidate before lo hi q x y w ->
     scanned_candidate after lo hi q x y w) ->
  (forall lo hi q x y w, pivot_touch pivot lo hi q x y w ->
     scanned_candidate after lo hi q x y w ->
     scanned_candidate before lo hi q x y w \/
       (lo = first /\ hi = last /\ q = count /\ x = a /\ y = b /\ w = width)) ->
  pivot_touch pivot first last count a b width ->
  scanned_candidate after first last count a b width ->
  1 <= result ->
  candidate cards first last count a b width result ->
  best_ok cards pivot (Z.min best result) after.
Proof.
  intros (Hnz & Hp0 & Hp1 & Hzero & Hcard & Hb0 & Hb1 & Hbound & Hattain & Hminimum)
    Hstay Hnew Hhit Hseen Hr Hcandidate.
  unfold best_ok.
  pose proof (Z.le_min_l best result) as Hle_best.
  pose proof (Z.le_min_r best result) as Hle_result.
  assert (Hpositive : 1 <= Z.min best result) by (apply Z.min_glb; lia).
  repeat split; try assumption; try lia.
  - intros Hstrict.
    destruct (Z_le_gt_dec best result) as [Hbest|Hresult].
    + rewrite Z.min_l in * by assumption.
      destruct (Hattain Hstrict) as (lo & hi & q & x & y & w & Hprevious & Htouch & Hscanned).
      exists lo, hi, q, x, y, w. split; [exact Hprevious|].
      split; [exact Htouch|]. eapply Hstay; eassumption.
    + rewrite Z.min_r by lia. exists first, last, count, a, b, width.
      split; [exact Hcandidate|]. auto.
  - intros lo hi q x y w other Hother Htouch Hscanned Hvalid.
    destruct (Hnew _ _ _ _ _ _ Htouch Hscanned) as [Hold|Heq].
    + specialize (Hminimum _ _ _ _ _ _ _ Hother Htouch Hold Hvalid). lia.
    + destruct Heq as [-> [-> [-> [-> [-> ->]]]]].
      pose proof (candidate_result_unique cards first last count a b width result other
        Hcandidate Hother). lia.
Qed.

Lemma need_inside_positive rank first last count a b width :
  first <= rank <= last ->
  1 <= count ->
  0 <= width ->
  0 < need rank first last count a b width.
Proof.
  intros [Hlo Hhi] Hcount Hwidth.
  unfold need.
  rewrite (proj2 (Z.leb_le _ _) Hlo), (proj2 (Z.leb_le _ _) Hhi).
  destruct (rank =? a), (rank =? b); cbn; lia.
Qed.

Lemma candidate_prefix_complete cards lo hi q a b w :
  try_params lo hi q a b w ->
  checked_move_prefix cards 15 lo hi q a b w ->
  feasible_candidate cards lo hi q a b w.
Proof.
  intros Hrange Hchecked i Hi. split.
  - apply need_nonneg. assumption.
  - apply Hchecked. exact Hi.
Qed.

Lemma minimum_hand_bounds cards result :
  hand cards -> minimum cards result -> 0 <= result <= 23.
Proof.
  intros Hhand [count [Heq [_ Hmin]]].
  pose proof (prefix_count_full cards Hhand) as Hpc.
  pose proof (prefix_count_nonneg cards 15 Hhand ltac:(lia)) as Hnonnegative.
  pose proof Hhand as [_ [_ [_ Htotal]]].
  specialize (Hmin _ (finishes_by_singles cards Hhand)).
  apply Nat2Z.inj_le in Hmin.
  rewrite Z2Nat.id in Hmin by exact Hnonnegative. lia.
Qed.




From AUXLib Require Import ListLib.

Lemma card_replace_here cur pos value :
  length cur = 15%nat -> 0 <= pos < 15 ->
  card (replace_Znth pos value cur) pos = value.
Proof.
  intros Hlen Hpos.
  change (Znth pos (replace_Znth pos value cur) 0 = value).
  apply Znth_replace_Znth_Same. rewrite Zlength_correct, Hlen. cbn. lia.
Qed.

Lemma card_replace_elsewhere cur pos index value :
  length cur = 15%nat -> 0 <= pos < 15 -> 0 <= index < 15 -> index <> pos ->
  card (replace_Znth pos value cur) index = card cur index.
Proof.
  intros Hlen Hpos Hindex Hneq.
  change (Znth index (replace_Znth pos value cur) 0 = Znth index cur 0).
  apply Znth_replace_Znth_Diff; rewrite ?Zlength_correct, ?Hlen; cbn; lia.
Qed.

Lemma length_cards_replace (cur : list Z) pos value :
  length (replace_Znth pos value cur) = length cur.
Proof.
  apply Nat2Z.inj. rewrite <- !Zlength_correct. apply Zlength_replace_Znth.
Qed.

Lemma prefix_applied_step old cur pos lo hi q a b w sign updated :
  prefix_applied old cur pos lo hi q a b w sign ->
  0 <= pos < 15 ->
  updated = card cur pos + sign * need pos lo hi q a b w ->
  prefix_applied old (replace_Znth pos updated cur) (pos + 1) lo hi q a b w sign.
Proof.
  intros [Hlen_old [Hlen_cur [Hbefore Hafter]]] Hpos Hupdated.
  unfold prefix_applied.
  rewrite length_cards_replace.
  split; [exact Hlen_old|]. split; [exact Hlen_cur|]. split.
  - intros index Hindex.
    destruct (Z.eq_dec index pos) as [->|Hneq].
    + rewrite card_replace_here by assumption.
      rewrite Hupdated, Hafter by lia. reflexivity.
    + rewrite card_replace_elsewhere by lia || assumption. apply Hbefore. lia.
  - intros index Hindex.
    rewrite card_replace_elsewhere by lia || assumption. apply Hafter. lia.
Qed.

Lemma prefix_applied_complete old cur lo hi q a b w sign :
  prefix_applied old cur 15 lo hi q a b w sign ->
  cur = apply_need old lo hi q a b w sign.
Proof.
  intros [Hlen_old [Hlen_cur [Hbefore _]]].
  apply nth_ext with (d := 0) (d' := 0).
  - rewrite apply_need_length. congruence.
  - intros n Hn.
    assert (Hz : 0 <= Z.of_nat n < 15) by lia.
    specialize (Hbefore (Z.of_nat n) Hz).
    rewrite <- (apply_need_card old lo hi q a b w sign (Z.of_nat n) Hlen_old Hz)
      in Hbefore.
    unfold card in Hbefore. now rewrite Nat2Z.id in Hbefore.
Qed.

Lemma hand_smaller_counts old cur :
  hand old -> length cur = 15%nat ->
  (forall pos, 0 <= pos < 15 -> 0 <= card cur pos <= card old pos) ->
  hand cur.
Proof.
  intros Hhand Hlen Hentries.
  destruct Hhand as [Hlen_old [Hregular [Hjoker Htotal]]].
  unfold hand. split; [exact Hlen|]. split; [|split].
  - intros pos Hpos. specialize (Hregular pos Hpos).
    specialize (Hentries pos ltac:(lia)). lia.
  - intros pos Hpos. specialize (Hjoker pos Hpos).
    specialize (Hentries pos ltac:(lia)). lia.
  - assert (Hsum : forall n : nat, (n <= 15)%nat ->
            prefix_count cur (Z.of_nat n) <= prefix_count old (Z.of_nat n)).
    {
      induction n as [|n IH]; intro Hlimit.
      - cbn. lia.
      - assert (Hpos : 0 <= Z.of_nat n < 15) by lia.
        specialize (IH ltac:(lia)). specialize (Hentries _ Hpos).
        replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
        rewrite (prefix_count_succ cur (Z.of_nat n)),
                (prefix_count_succ old (Z.of_nat n)) by lia.
        lia.
    }
    specialize (Hsum 15%nat ltac:(lia)). change (prefix_count cur 15 <= prefix_count old 15) in Hsum.
    rewrite (prefix_count_full_length cur Hlen),
            (prefix_count_full_length old Hlen_old) in Hsum.
    lia.
Qed.

Lemma subtracted_prefix_is_hand old cur pos lo hi q a b w :
  hand old ->
  feasible_candidate old lo hi q a b w ->
  try_subtract_state old cur pos lo hi q a b w ->
  hand cur.
Proof.
  intros Hhand Hfit [_ [Hlen [Hprefix Hsuffix]]].
  apply (hand_smaller_counts old cur Hhand Hlen).
  intros index Hindex. specialize (Hfit index Hindex).
  destruct (Z_lt_ge_dec index pos) as [Hlt|Hge].
  - rewrite Hprefix by lia. lia.
  - rewrite Hsuffix by lia. lia.
Qed.

Lemma restore_begin old lo hi q a b w :
  length old = 15%nat ->
  let residual := subtract_need old lo hi q a b w in
  try_restore_state old residual residual 0 lo hi q a b w.
Proof.
  intros Hlen residual.
  split; [reflexivity|]. split.
  - apply prefix_applied_zero. unfold residual. now rewrite subtract_need_length.
  - intros i Hi. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)). reflexivity.
Qed.

Lemma restore_step old cur residual pos lo hi q a b w updated :
  length old = 15%nat ->
  try_restore_state old cur residual pos lo hi q a b w ->
  0 <= pos < 15 ->
  updated = card cur pos + need pos lo hi q a b w ->
  try_restore_state old (replace_Znth pos updated cur) residual
    (pos + 1) lo hi q a b w.
Proof.
  intros Hlen [Hres [Hprefix Hcurrent]] Hpos Hupdated.
  pose proof Hprefix as [_ [Hlen_cur [_ Hsuffix]]].
  split; [exact Hres|]. split.
  - eapply prefix_applied_step; try eassumption; lia.
  - intros i Hi.
    destruct (Z.eq_dec i pos) as [->|Hneq].
    + rewrite card_replace_here by assumption.
      rewrite (proj2 (Z.ltb_lt pos (pos+1)) ltac:(lia)), Hupdated.
      rewrite Hsuffix by lia. rewrite Hres.
      rewrite apply_need_subtract_card by assumption. lia.
    + rewrite card_replace_elsewhere by lia || assumption.
      rewrite Hcurrent by exact Hi.
      destruct (i <? pos) eqn:Hcmp.
      * apply Z.ltb_lt in Hcmp.
        rewrite (proj2 (Z.ltb_lt i (pos+1)) ltac:(lia)). reflexivity.
      * apply Z.ltb_ge in Hcmp.
        rewrite (proj2 (Z.ltb_ge i (pos+1)) ltac:(lia)). reflexivity.
Qed.

Lemma restore_complete old cur residual lo hi q a b w :
  length old = 15%nat ->
  try_restore_state old cur residual 15 lo hi q a b w ->
  cur = old.
Proof.
  intros Hlen [_ [[_ [Hcur _]] Hcards]].
  apply nth_ext with (d:=0) (d':=0); [congruence|].
  intros n Hn.
  specialize (Hcards (Z.of_nat n) ltac:(lia)).
  rewrite (proj2 (Z.ltb_lt (Z.of_nat n) 15) ltac:(lia)) in Hcards.
  unfold card in Hcards. now rewrite Nat2Z.id in Hcards.
Qed.

Lemma candidate_from_recursive_answer old lo hi q a b w value :
  length old = 15%nat ->
  feasible_candidate old lo hi q a b w ->
  minimum (subtract_need old lo hi q a b w) value ->
  candidate old lo hi q a b w (value + 1).
Proof.
  intros Hlen Hfit Hmin. left.
  exists (subtract_need old lo hi q a b w).
  split; [now rewrite subtract_need_length|]. split.
  - intros index Hindex. split; [exact (Hfit _ Hindex)|].
    rewrite apply_need_subtract_card by assumption. reflexivity.
  - exists value. split; [exact Hmin|lia].
Qed.






Lemma subtract_step old cur pos lo hi q a b w :
  try_subtract_state old cur pos lo hi q a b w ->
  0 <= pos < 15 ->
  try_subtract_state old
    (replace_Znth pos (Znth pos cur 0 - need pos lo hi q a b w) cur)
    (pos+1) lo hi q a b w.
Proof.
  intros Hstate Hpos. unfold try_subtract_state in *.
  eapply prefix_applied_step; [exact Hstate|exact Hpos|].
  change (Znth pos cur 0 - need pos lo hi q a b w =
          Znth pos cur 0 + (-1) * need pos lo hi q a b w).
  lia.
Qed.

Lemma subtract_step_hand old cur pos lo hi q a b w :
  hand old ->
  feasible_candidate old lo hi q a b w ->
  try_subtract_state old cur pos lo hi q a b w ->
  0 <= pos < 15 ->
  hand (replace_Znth pos (Znth pos cur 0 - need pos lo hi q a b w) cur).
Proof.
  intros Hhand Hfeas Hstate Hpos.
  eapply subtracted_prefix_is_hand; [exact Hhand|exact Hfeas|].
  now apply subtract_step.
Qed.


Lemma exclusive_prefix_next index cursor :
  index < cursor + 1 <-> index < cursor \/ index = cursor.
Proof. lia. Qed.

Lemma run_length_bounds count first last :
  straight count first last ->
  minimum_run_length count <= last - first + 1.
Proof.
  intros [_ [_ [_ [_ [_ [Hone|[Htwo|Hthree]]]]]]].
  - destruct Hone as [-> Hlength]. exact Hlength.
  - destruct Htwo as [-> Hlength]. exact Hlength.
  - destruct Hthree as [-> Hlength]. exact Hlength.
Qed.


Lemma checked_move_prefix_next h rank lo hi q a b w :
  checked_move_prefix h rank lo hi q a b w ->
  need rank lo hi q a b w <= card h rank ->
  checked_move_prefix h (rank+1) lo hi q a b w.
Proof.
  intros Hprevious Hcurrent index Hindex.
  destruct (Z_lt_ge_dec index rank).
  - apply Hprevious. lia.
  - replace index with rank by lia. exact Hcurrent.
Qed.


Lemma best_enter_run_row h pivot best count first min_length :
  0 <= first -> 2 <= min_length ->
  min_length = minimum_run_length count ->
  best_after_run_prefix h pivot best count first 0 ->
  best_after_run_prefix h pivot best count first (first+min_length-1).
Proof.
  intros Hfirst Hmin Htable Hbefore.
  unfold best_after_run_prefix in *.
  eapply best_ok_same_scan; [exact Hbefore|].
  intros lo hi q a b w Htouch.
  cbn [scanned_candidate].
  split; intros [Hg|[Hr|[Hshape Horder]]]; try tauto.
  - right; right; split; [exact Hshape|].
    destruct Horder as [Hq | [Hq [Hlo | [Hlo Hhi]]]].
    + left; exact Hq.
    + right. split; [exact Hq|]. left. exact Hlo.
    + right. split; [exact Hq|]. right. split; [exact Hlo|]. lia.
  - right; right; split; [exact Hshape|].
    destruct Horder as [Hq | [Hq [Hlo | [Hlo Hhi]]]].
    + left; exact Hq.
    + right. split; [exact Hq|]. left. exact Hlo.
    + subst q lo.
      destruct Hshape as [_ [_ [_ Hshape]]].
      pose proof (run_length_bounds count first hi Hshape) as Hlong.
      lia.
Qed.

Lemma best_consider_run h pivot best count first last min_length result :
  1 <= count <= 3 -> 0 <= first -> first <= pivot <= last ->
  last < 12 -> first+min_length-1 <= last ->
  min_length = minimum_run_length count ->
  1 <= result -> candidate h first last count (-1) (-1) 0 result ->
  best_after_run_prefix h pivot best count first last ->
  best_after_run_prefix h pivot (Z.min best result) count first (last+1).
Proof.
  intros Hcount Hfirst Hhit Hlast Hlen Htable Hr Hresult Hbefore.
  unfold best_after_run_prefix in *.
  apply (best_ok_consider_move h pivot best
    (phase_straights pivot count first last) (phase_straights pivot count first (last+1))
    first last count (-1) (-1) 0 result Hbefore).
  - intros lo hi q a b w _. cbn [scanned_candidate].
    intros [Hg|[Hrkt|[Hshape Horder]]]; try tauto.
    right; right; split; [exact Hshape|].
    destruct Horder as [Hq | [Hq [Hlo | [Hlo Hhi]]]].
    + left; exact Hq.
    + right. split; [exact Hq|]. left. exact Hlo.
    + right. split; [exact Hq|]. right. split; [exact Hlo|]. lia.
  - intros lo hi q a b w _. cbn [scanned_candidate].
    intros [Hg|[Hrkt|[Hshape Horder]]]; try tauto.
    destruct Horder as [Hq | [Hq [Hlo | [Hlo Hhi]]]].
    + left. right. right. split; [exact Hshape|]. now left.
    + left. right. right. split; [exact Hshape|].
      right. split; [exact Hq|]. now left.
    + destruct (Z.eq_dec hi last) as [->|Hdiff].
      * right. destruct Hshape as (Ha & Hb & Hw & Hrun).
        repeat split; assumption.
      * left. right. right. split; [exact Hshape|].
        right. split; [exact Hq|]. right. split; [exact Hlo|]. lia.
  - left; exact Hhit.
  - cbn [scanned_candidate]. right. right. split.
    + unfold straight_candidate, straight.
      destruct Hcount as [Hc1 Hc3].
      repeat split; try lia.
      destruct (Z.eq_dec count 1) as [->|Hnot1].
      * change (min_length = 5) in Htable. left. lia.
      * destruct (Z.eq_dec count 2) as [->|Hnot2].
        { change (min_length = 3) in Htable. right. left. lia. }
        assert (count = 3) by lia. subst count.
        change (min_length = 2) in Htable. right. right. lia.
    + right; split; [reflexivity|]. right; split; [reflexivity|lia].
  - exact Hr.
  - exact Hresult.
Qed.


Lemma quad_prefix_width_monotone pivot body a b width lo hi q x y w :
  scanned_candidate (phase_fours pivot body a b width) lo hi q x y w ->
  scanned_candidate (phase_fours pivot body a b (width+1)) lo hi q x y w.
Proof.
  cbn [scanned_candidate]. rewrite exclusive_prefix_next. tauto.
Qed.

Lemma quad_prefix_width_new pivot body a b width lo hi q x y w :
  scanned_candidate (phase_fours pivot body a b (width+1)) lo hi q x y w ->
  scanned_candidate (phase_fours pivot body a b width) lo hi q x y w \/
  (lo = body /\ hi = body /\ q = 4 /\ x = a /\ y = b /\ w = width).
Proof.
  cbn [scanned_candidate]. rewrite exclusive_prefix_next.
  intros [Hgroup|[Hrocket|[Hrun|[Htriple|[Hquad Horder]]]]]; try tauto.
  destruct Horder as [Hlo|[Hlo [Hfirst|[Hfirst [Hsecond|[Hsecond [Hwidth|Hwidth]]]]]]];
    try tauto.
  right. unfold four_two_wings in Hquad.
  intuition congruence.
Qed.

Lemma best_quad_skip_pivot h pivot best body a b width :
  pivot <> body -> pivot <> a -> pivot <> b ->
  best_after_quad_prefix h pivot best body a b width ->
  best_after_quad_prefix h pivot best body a b (width+1).
Proof.
  intros Hbody Ha Hb Hbefore.
  unfold best_after_quad_prefix in *.
  eapply best_ok_same_scan; [exact Hbefore|].
  intros lo hi q x y w Htouch. split.
  - apply quad_prefix_width_monotone.
  - intro Hafter.
    destruct (quad_prefix_width_new pivot body a b width lo hi q x y w Hafter)
      as [Hprevious|Heq]; [exact Hprevious|].
    destruct Heq as (-> & -> & -> & -> & -> & ->).
    unfold pivot_touch in Htouch. lia.
Qed.

Lemma best_consider_quad h pivot best body a b width result :
  0 <= body < 13 -> 0 <= a <= b -> b < 15 ->
  a <> body -> b <> body -> 1 <= width <= 2 ->
  (width = 2 -> b < 13) ->
  (pivot = body \/ pivot = a \/ pivot = b) ->
  1 <= result -> candidate h body body 4 a b width result ->
  best_after_quad_prefix h pivot best body a b width ->
  best_after_quad_prefix h pivot (Z.min best result) body a b (width+1).
Proof.
  intros Hbody Hab Hb HaDiff HbDiff Hwidth Hpair Hhit Hr Hresult Hbefore.
  unfold best_after_quad_prefix in *.
  apply (best_ok_consider_move h pivot best
    (phase_fours pivot body a b width) (phase_fours pivot body a b (width+1))
    body body 4 a b width result Hbefore).
  - intros; now apply quad_prefix_width_monotone.
  - intros; now apply quad_prefix_width_new.
  - unfold pivot_touch. intuition lia.
  - cbn [scanned_candidate]. right. right. right. right. split.
    + unfold four_two_wings. intuition lia.
    + right; split; [reflexivity|]. right; split; [reflexivity|].
      right; split; [reflexivity|lia].
  - exact Hr.
  - exact Hresult.
Qed.


Lemma best_enter_quad_scan h pivot best body :
  best_after_triple_prefix h pivot best body 15 1 ->
  best_after_quad_prefix h pivot best body 0 0 1.
Proof.
  unfold best_after_triple_prefix, best_after_quad_prefix.
  intro Hscan.
  eapply best_ok_same_scan; [exact Hscan|].
  intros lo hi q a b w _. cbn [scanned_candidate].
  split.
  - intros [Hg|[Hr|[Hrun|[Htriple|Hquad]]]].
    + tauto.
    + tauto.
    + tauto.
    + destruct Htriple as [Hshape Hposition].
      right. right. right. left. split; [exact Hshape|].
      destruct Hposition as [Hbefore|[Hat _]]; lia.
    + destruct Hquad as [Hshape Hbefore].
      right. right. right. right. split; [exact Hshape|]. now left.
  - intros [Hg|[Hr|[Hrun|[Htriple|Hquad]]]].
    + tauto.
    + tauto.
    + tauto.
    + destruct Htriple as [Hshape Hposition].
      right. right. right. left. split; [exact Hshape|].
      destruct (Z.eq_dec lo body) as [Hat|Hbefore].
      * right. split; [exact Hat|]. left.
        unfold triple_wing in Hshape. intuition lia.
      * left. lia.
    + destruct Hquad as [Hshape Hposition].
      right. right. right. right. split; [exact Hshape|].
      unfold four_two_wings in Hshape.
      destruct Hposition as [Hbefore|[Hat Hrest]]; [exact Hbefore|].
      intuition lia.
Qed.
