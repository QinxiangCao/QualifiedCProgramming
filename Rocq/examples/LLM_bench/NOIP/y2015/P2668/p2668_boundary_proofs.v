From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Import p2668_tactics.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Lemma best_next_body_rank h pivot best body :
  best_after_quad_prefix h pivot best body 15 0 1 ->
  best_after_triple_prefix h pivot best (body+1) 0 1.
Proof.
  unfold best_after_quad_prefix, best_after_triple_prefix.
  intro Hscan.
  eapply best_ok_same_scan; [exact Hscan|].
  intros lo hi q a b w _. cbn [scanned_candidate].
  split.
  - intros [Hg|[Hr|[Hrun|[Htriple|Hquad]]]].
    + tauto.
    + tauto.
    + tauto.
    + destruct Htriple as [Hshape Hposition].
      right. right. right. left. split; [exact Hshape|]. left. lia.
    + destruct Hquad as [Hshape Hposition].
      right. right. right. right. split; [exact Hshape|].
      destruct Hposition as [Hbefore|[Hat _]]; lia.
  - intros [Hg|[Hr|[Hrun|[Htriple|Hquad]]]].
    + tauto.
    + tauto.
    + tauto.
    + destruct Htriple as [Hshape Hposition].
      right. right. right. left. split; [exact Hshape|].
      destruct Hposition as [Hbefore|[Hat Hrest]]; [lia|].
      unfold triple_wing in Hshape. intuition lia.
    + destruct Hquad as [Hshape Hposition].
      right. right. right. right. split; [exact Hshape|].
      destruct (Z.eq_dec lo body) as [Hat|Hbefore].
      * right. split; [exact Hat|]. left.
        unfold four_two_wings in Hshape. intuition lia.
      * left. lia.
Qed.

Lemma next_rank_scan_checked : cards_solve_entail_wit_24.
Proof.
  unfold cards_solve_entail_wit_24. left.
  intros cards address scanned rank best pivot Hstop Hhand Hscan Hp0 Hp14 Hr0 Hr13 Hs0 Hs15.
  assert (scanned = 15) by lia. subst scanned.
  pose proof (best_next_body_rank cards pivot best rank Hscan) as Hnext.
  unfold derivable1, andp.
  intros memory Hmemory.
  split; [|exact Hmemory].
  assert (Hnext0 : 0 <= rank + 1) by lia.
  assert (Hnext13 : rank + 1 <= 13) by lia.
  exact (conj (conj (conj (conj (conj Hhand Hnext) Hp0) Hp14) Hnext0) Hnext13).
Qed.
