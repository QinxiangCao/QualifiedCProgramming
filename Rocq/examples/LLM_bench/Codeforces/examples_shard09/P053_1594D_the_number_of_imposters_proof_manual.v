From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P053_1594D_the_number_of_imposters_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P053_1594D_the_number_of_imposters_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P053_1594D_the_number_of_imposters_lib.
Local Open Scope sac.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hseg : forall (p : nat) (x lo hi : Z),
            hi - lo = Z.of_nat p ->
            IntArray.seg_shape x lo hi
            |-- EX l, “ Zlength l = hi - lo ” && IntArray.seg x lo hi l).
  { clear.
    induction p as [| p IH]; intros x lo hi Hp.
    - assert (hi = lo) as He by lia. subst hi.
      rewrite IntArray.seg_shape_empty.
      Exists (@nil Z).
      rewrite IntArray.seg_empty.
      split_pure_spatial.
      + cancel.
      + split_pures.
        * dump_pre_spatial. rewrite Zlength_nil. lia.
        * dump_pre_spatial. lia.
    - assert (lo < hi) as Hlt by lia.
      rewrite (IntArray.seg_shape_unfold x lo hi Hlt).
      Intros a.
      sep_apply_l_atomic (IH x (lo + 1) hi).
      + dump_pre_spatial. lia.
      + Intros l.
        Exists (a :: l).
        rewrite (IntArray.seg_unfold x lo hi l a).
        split_pure_spatial.
        * cancel.
        * split_pures. dump_pre_spatial. rewrite Zlength_cons. lia. }
  assert (Hfull : forall (x local_n : Z),
            0 <= local_n ->
            IntArray.full_shape x local_n
            |-- EX l, “ Zlength l = local_n ” && IntArray.full x local_n l).
  { clear - Hseg.
    intros x local_n Hn.
    sep_apply_l_atomic (IntArray.full_shape_to_seg_shape x local_n).
    sep_apply_l_atomic (Hseg (Z.to_nat local_n) x 0 local_n).
    - dump_pre_spatial. lia.
    - Intros l.
      Exists l.
      sep_apply_l_atomic (IntArray.seg_to_full x 0 local_n l).
      replace (x + 0 * sizeof ( INT )) with x by lia.
      replace (local_n - 0) with local_n by lia.
      split_pure_spatial.
      + cancel.
      + split_pures. dump_pre_spatial. lia. }
  sep_apply_l_atomic (Hfull head (n + 1)).
  - dump_pre_spatial. lia.
  - Intros hs.
    sep_apply_l_atomic (Hfull nxt (2 * m)).
    + dump_pre_spatial. pose proof (Zlength_nonneg comments). lia.
    + Intros ns.
      sep_apply_l_atomic (Hfull to (2 * m)).
      * dump_pre_spatial. pose proof (Zlength_nonneg comments). lia.
      * Intros ts.
        sep_apply_l_atomic (Hfull wt (2 * m)).
        -- dump_pre_spatial. pose proof (Zlength_nonneg comments). lia.
        -- Intros ws.
           sep_apply_l_atomic (Hfull color (n + 1)).
           ++ dump_pre_spatial. lia.
           ++ Intros cs.
              sep_apply_l_atomic (Hfull stack_ (n + 1)).
              ** dump_pre_spatial. lia.
              ** Intros ks.
                 Exists hs ns ts ws cs ks.
                 split_pure_spatial.
                 --- do 9 cancel.
                 --- split_pures; dump_pre_spatial;
                     try (unfold HeadsInitialised; intros; lia);
                     try (pose proof (Zlength_nonneg comments); lia);
                     try assumption.
                     intros i Hi.
                     specialize (PreH4 i Hi) as Hb.
                     specialize (PreH9 i Hi) as Hm.
                     intuition (auto with *).
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_1 : solver_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold HeadsInitialised in *. intros j Hj.
  destruct (Z.eq_dec j v) as [Heq | Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH19. lia.
Qed.

Lemma proof_of_solver_entail_wit_2_split_goal_2 : solver_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__forward_star_build_step. assumption.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_1 : solver_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ForwardStarRanges. split.
  - intros u Hu. unfold HeadsInitialised in PreH19. rewrite PreH19 by lia. lia.
  - intros e He. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_2 : solver_entail_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ForwardStar.
  repeat split; try lia.
  intros u Hu.
  exists (@nil Z).
  split.
  - rewrite PreH19 by lia.
    apply adj_end.
  - split.
    + constructor.
    + intros e.
      split.
      * intros Hin. inversion Hin.
      * intros He. lia.
Qed.

Lemma proof_of_solver_entail_wit_3_split_goal_3 : solver_entail_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  specialize (PreH10 q). intuition congruence.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_3_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_1 : solver_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ForwardStarRanges in *.
  destruct PreH15 as [Hheads Hedges].
  unfold ForwardStar in PreH14.
  destruct PreH14 as [Hhs [Hns [Hts [Hws Hstar]]]].
  pose proof (PreH10 i ltac:(lia)) as Hi.
  assert (Hsrc : 1 <= Znth i comment_sources 0 <= n) by tauto.
  assert (Hdst : 1 <= Znth i comment_targets 0 <= n) by tauto.
  assert (Hneq : Znth i comment_sources 0 <> Znth i comment_targets 0) by tauto.
  assert (Hkind : Znth i comment_kinds 0 = 0 \/ Znth i comment_kinds 0 = 1) by tauto.
  split.
  - intros u Hu.
    destruct (Z.eq_dec u (Znth i comment_targets 0)) as [-> | Hudst].
    + rewrite Znth_replace_Znth_Same.
      * lia.
      * rewrite Zlength_replace_Znth__forward_star_build_step, Hhs. lia.
    + rewrite Znth_replace_Znth_Diff.
      * destruct (Z.eq_dec u (Znth i comment_sources 0)) as [-> | Husrc].
        -- rewrite Znth_replace_Znth_Same; lia.
        -- rewrite Znth_replace_Znth_Diff; try lia.
           pose proof (Hheads u Hu). lia.
      * rewrite Zlength_replace_Znth__forward_star_build_step, Hhs. lia.
      * rewrite Zlength_replace_Znth__forward_star_build_step, Hhs. lia.
      * lia.
  - intros e He.
    destruct (Z.eq_dec e (2 * i + 1)) as [-> | Heodd].
    + rewrite Znth_replace_Znth_Same by
          (rewrite Zlength_replace_Znth__forward_star_build_step, Hns; lia).
      rewrite Znth_replace_Znth_Same by
          (rewrite Zlength_replace_Znth__forward_star_build_step, Hts; lia).
      rewrite Znth_replace_Znth_Same by
          (rewrite Zlength_replace_Znth__forward_star_build_step, Hws; lia).
      rewrite Znth_replace_Znth_Diff; try lia.
      pose proof (Hheads (Znth i comment_targets 0) Hdst). lia.
    + destruct (Z.eq_dec e (2 * i)) as [-> | Heven].
      * assert (Hnxtval :
          Znth (2 * i)
            (replace_Znth (2 * i + 1)
              (Znth (Znth i comment_targets 0)
                (replace_Znth (Znth i comment_sources 0) (2 * i) hs) 0)
              (replace_Znth (2 * i) (Znth (Znth i comment_sources 0) hs 0) ns)) 0 =
          Znth (Znth i comment_sources 0) hs 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hns; lia).
          rewrite Znth_replace_Znth_Same; lia. }
        assert (Htoval :
          Znth (2 * i)
            (replace_Znth (2 * i + 1) (Znth i comment_sources 0)
              (replace_Znth (2 * i) (Znth i comment_targets 0) ts)) 0 =
          Znth i comment_targets 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hts; lia).
          rewrite Znth_replace_Znth_Same; lia. }
        assert (Hwtval :
          Znth (2 * i)
            (replace_Znth (2 * i + 1) (Znth i comment_kinds 0)
              (replace_Znth (2 * i) (Znth i comment_kinds 0) ws)) 0 =
          Znth i comment_kinds 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hws; lia).
          rewrite Znth_replace_Znth_Same; lia. }
        rewrite Hnxtval, Htoval, Hwtval.
        pose proof (Hheads (Znth i comment_sources 0) Hsrc).
        repeat split; try lia; assumption.
      * assert (Hedgeold : 0 <= e < 2 * i) by lia.
        specialize (Hedges e Hedgeold).
        assert (Hnxtval :
          Znth e
            (replace_Znth (2 * i + 1)
              (Znth (Znth i comment_targets 0)
                (replace_Znth (Znth i comment_sources 0) (2 * i) hs) 0)
              (replace_Znth (2 * i) (Znth (Znth i comment_sources 0) hs 0) ns)) 0 =
          Znth e ns 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hns; lia).
          rewrite Znth_replace_Znth_Diff; lia. }
        assert (Htoval :
          Znth e
            (replace_Znth (2 * i + 1) (Znth i comment_sources 0)
              (replace_Znth (2 * i) (Znth i comment_targets 0) ts)) 0 =
          Znth e ts 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hts; lia).
          rewrite Znth_replace_Znth_Diff; lia. }
        assert (Hwtval :
          Znth e
            (replace_Znth (2 * i + 1) (Znth i comment_kinds 0)
              (replace_Znth (2 * i) (Znth i comment_kinds 0) ws)) 0 =
          Znth e ws 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hws; lia).
          rewrite Znth_replace_Znth_Diff; lia. }
        rewrite Hnxtval, Htoval, Hwtval.
        destruct Hedges as [Hnxt [Hto Hwt]].
        repeat split; try lia; assumption.
Qed.

Lemma proof_of_solver_entail_wit_4_split_goal_2 : solver_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ForwardStar in *.
  destruct PreH14 as [Hhs [Hns [Hts [Hws [Hki [Hkcomments [Hobs Hadjs]]]]]]].
  pose proof (PreH10 i ltac:(lia)) as Hi.
  assert (Hsrc : 1 <= Znth i comment_sources 0 <= n) by tauto.
  assert (Hdst : 1 <= Znth i comment_targets 0 <= n) by tauto.
  assert (Hneq : Znth i comment_sources 0 <> Znth i comment_targets 0) by tauto.
  assert (Hsrcmeta : Znth i comment_sources 0 =
      fst (fst (Znth i comments inhabitant))) by tauto.
  assert (Hdstmeta : Znth i comment_targets 0 =
      snd (fst (Znth i comments inhabitant))) by tauto.
  assert (Hwtmeta : Znth i comment_kinds 0 =
      snd (Znth i comments inhabitant)) by tauto.
  assert (Hcat : comment_at comments i = Znth i comments inhabitant).
  { unfold comment_at. apply Znth_indep. lia. }
  assert (Hdiv_even : (2 * i) / 2 = i).
  { rewrite Z.mul_comm, Z.div_mul; lia. }
  assert (Hdiv_odd : (2 * i + 1) / 2 = i).
  { replace (2 * i + 1) with (1 + i * 2) by ring.
    rewrite Z.div_add by lia. reflexivity. }
  assert (Heven_even : Z.even (2 * i) = true).
  { rewrite Z.even_mul. reflexivity. }
  assert (Heven_odd : Z.even (2 * i + 1) = false).
  { replace (2 * i + 1) with (1 + 2 * i) by ring.
    rewrite Z.even_add, Z.even_mul. reflexivity. }
  assert (Hsrc_even : edge_src comments (2 * i) = Znth i comment_sources 0).
  { unfold edge_src. rewrite Hdiv_even, Hcat, Heven_even.
    rewrite triple_src__forward_star_build_step.
    symmetry; exact Hsrcmeta. }
  assert (Hsrc_odd : edge_src comments (2 * i + 1) = Znth i comment_targets 0).
  { unfold edge_src. rewrite Hdiv_odd, Hcat, Heven_odd.
    rewrite triple_dst__forward_star_build_step.
    symmetry; exact Hdstmeta. }
  assert (Hdst_even : edge_dst comments (2 * i) = Znth i comment_targets 0).
  { unfold edge_dst. rewrite Hdiv_even, Hcat, Heven_even.
    rewrite triple_dst__forward_star_build_step.
    symmetry; exact Hdstmeta. }
  assert (Hdst_odd : edge_dst comments (2 * i + 1) = Znth i comment_sources 0).
  { unfold edge_dst. rewrite Hdiv_odd, Hcat, Heven_odd.
    rewrite triple_src__forward_star_build_step.
    symmetry; exact Hsrcmeta. }
  assert (Hwt_even : edge_wt comments (2 * i) = Znth i comment_kinds 0).
  { unfold edge_wt. rewrite Hdiv_even, Hcat.
    rewrite triple_wt__forward_star_build_step.
    symmetry; exact Hwtmeta. }
  assert (Hwt_odd : edge_wt comments (2 * i + 1) = Znth i comment_kinds 0).
  { unfold edge_wt. rewrite Hdiv_odd, Hcat.
    rewrite triple_wt__forward_star_build_step.
    symmetry; exact Hwtmeta. }
  set (hs' := replace_Znth (Znth i comment_targets 0) (2 * i + 1)
      (replace_Znth (Znth i comment_sources 0) (2 * i) hs)).
  set (ns' := replace_Znth (2 * i + 1)
      (Znth (Znth i comment_targets 0)
        (replace_Znth (Znth i comment_sources 0) (2 * i) hs) 0)
      (replace_Znth (2 * i) (Znth (Znth i comment_sources 0) hs 0) ns)).
  set (ts' := replace_Znth (2 * i + 1) (Znth i comment_sources 0)
      (replace_Znth (2 * i) (Znth i comment_targets 0) ts)).
  set (ws' := replace_Znth (2 * i + 1) (Znth i comment_kinds 0)
      (replace_Znth (2 * i) (Znth i comment_kinds 0) ws)).
  change (Zlength hs' = n + 1 /\
    Zlength ns' = 2 * m /\ Zlength ts' = 2 * m /\ Zlength ws' = 2 * m /\
    0 <= i + 1 <= m /\ i + 1 <= Zlength comments /\
    (forall e, 0 <= e < 2 * (i + 1) -> Znth e ts' 0 = edge_dst comments e /\ Znth e ws' 0 = edge_wt comments e) /\
    (forall u, 1 <= u <= n -> exists es, AdjChain ns' (Znth u hs' 0) es /\ NoDup es /\
      forall e, In e es <-> 0 <= e < 2 * (i + 1) /\ edge_src comments e = u)).
  repeat apply conj.
  - subst hs'. rewrite !Zlength_replace_Znth__forward_star_build_step. exact Hhs.
  - subst ns'. rewrite !Zlength_replace_Znth__forward_star_build_step. exact Hns.
  - subst ts'. rewrite !Zlength_replace_Znth__forward_star_build_step. exact Hts.
  - subst ws'. rewrite !Zlength_replace_Znth__forward_star_build_step. exact Hws.
  - lia.
  - lia.
  - lia.
  - intros edge He.
    destruct (Z.eq_dec edge (2 * i + 1)) as [-> | Heodd].
    + subst ts' ws'.
      rewrite !Znth_replace_Znth_Same; try rewrite Zlength_replace_Znth__forward_star_build_step; try lia.
    + destruct (Z.eq_dec edge (2 * i)) as [-> | Heven].
      * subst ts' ws'.
        assert (Htoval :
          Znth (2 * i)
            (replace_Znth (2 * i + 1) (Znth i comment_sources 0)
              (replace_Znth (2 * i) (Znth i comment_targets 0) ts)) 0 =
          Znth i comment_targets 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hts; lia).
          rewrite Znth_replace_Znth_Same; lia. }
        assert (Hwtval :
          Znth (2 * i)
            (replace_Znth (2 * i + 1) (Znth i comment_kinds 0)
              (replace_Znth (2 * i) (Znth i comment_kinds 0) ws)) 0 =
          Znth i comment_kinds 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hws; lia).
          rewrite Znth_replace_Znth_Same; lia. }
        rewrite Htoval, Hwtval, Hdst_even, Hwt_even. tauto.
      * assert (Hedgeold : 0 <= edge < 2 * i) by lia.
        specialize (Hobs edge Hedgeold).
        subst ts' ws'.
        assert (Htoval :
          Znth edge
            (replace_Znth (2 * i + 1) (Znth i comment_sources 0)
              (replace_Znth (2 * i) (Znth i comment_targets 0) ts)) 0 =
          Znth edge ts 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hts; lia).
          rewrite Znth_replace_Znth_Diff; lia. }
        assert (Hwtval :
          Znth edge
            (replace_Znth (2 * i + 1) (Znth i comment_kinds 0)
              (replace_Znth (2 * i) (Znth i comment_kinds 0) ws)) 0 =
          Znth edge ws 0).
        { rewrite Znth_replace_Znth_Diff by
              (try rewrite Zlength_replace_Znth__forward_star_build_step;
               try rewrite Hws; lia).
          rewrite Znth_replace_Znth_Diff; lia. }
        rewrite Htoval, Hwtval. exact Hobs.
  - intros u Hu.
    specialize (Hadjs u Hu).
    destruct Hadjs as [es [Hchain [Hnodup Hmem]]].
    assert (Hchain' : AdjChain ns' (Znth u hs 0) es).
    { eapply AdjChain_ext__forward_star_build_step; [exact Hchain|].
      intros x Hx. apply Hmem in Hx. destruct Hx as [Hx _].
      subst ns'.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Zlength_replace_Znth__forward_star_build_step; try rewrite Hns; lia).
      rewrite Znth_replace_Znth_Diff; lia. }
    assert (Hheadsrc : Znth (Znth i comment_sources 0) hs' 0 = 2 * i).
    { subst hs'.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Zlength_replace_Znth__forward_star_build_step; try rewrite Hhs; lia).
      rewrite Znth_replace_Znth_Same; lia. }
    assert (Hheaddst : Znth (Znth i comment_targets 0) hs' 0 = 2 * i + 1).
    { subst hs'. rewrite Znth_replace_Znth_Same.
      - reflexivity.
      - rewrite Zlength_replace_Znth__forward_star_build_step, Hhs. lia. }
    assert (Hnexteven : Znth (2 * i) ns' 0 = Znth (Znth i comment_sources 0) hs 0).
    { subst ns'.
      rewrite Znth_replace_Znth_Diff by
        (try rewrite Zlength_replace_Znth__forward_star_build_step; try rewrite Hns; lia).
      rewrite Znth_replace_Znth_Same; lia. }
    assert (Hnextodd : Znth (2 * i + 1) ns' 0 = Znth (Znth i comment_targets 0) hs 0).
    { subst ns'.
      rewrite Znth_replace_Znth_Same by
        (rewrite Zlength_replace_Znth__forward_star_build_step, Hns; lia).
      rewrite Znth_replace_Znth_Diff; try lia. }
    destruct (Z.eq_dec u (Znth i comment_sources 0)) as [-> | Husrc].
    + exists ((2 * i) :: es).
      repeat apply conj.
      * rewrite Hheadsrc. constructor; [lia|].
        rewrite Hnexteven. exact Hchain'.
      * constructor.
        -- intro Hin. apply Hmem in Hin. lia.
        -- exact Hnodup.
      * intros edge.
        change ((2 * i = edge \/ In edge es) <->
          0 <= edge < 2 * (i + 1) /\ edge_src comments edge = Znth i comment_sources 0).
        split.
        -- intros [Hnew | Hold].
           ++ subst edge. apply conj.
              ** apply conj; lia.
              ** exact Hsrc_even.
           ++ apply Hmem in Hold. destruct Hold as [Hb Hs]. split; [lia|exact Hs].
        -- intros [Hb Hs].
           destruct (Z.eq_dec edge (2 * i)) as [-> | Hneweven].
           ++ left; reflexivity.
           ++ destruct (Z.eq_dec edge (2 * i + 1)) as [-> | Hnewodd].
              ** rewrite Hsrc_odd in Hs. exfalso. apply Hneq. symmetry; exact Hs.
              ** right. apply Hmem. split; [lia|exact Hs].
    + destruct (Z.eq_dec u (Znth i comment_targets 0)) as [-> | Hudst].
      * exists ((2 * i + 1) :: es).
        repeat apply conj.
        -- rewrite Hheaddst. constructor; [lia|].
           rewrite Hnextodd. exact Hchain'.
        -- constructor.
           ++ intro Hin. apply Hmem in Hin. lia.
           ++ exact Hnodup.
        -- intros edge.
           change ((2 * i + 1 = edge \/ In edge es) <->
             0 <= edge < 2 * (i + 1) /\ edge_src comments edge = Znth i comment_targets 0).
           split.
           ++ intros [Hnew | Hold].
              ** subst edge. split; [lia|exact Hsrc_odd].
              ** apply Hmem in Hold. destruct Hold as [Hb Hs]. split; [lia|exact Hs].
           ++ intros [Hb Hs].
              destruct (Z.eq_dec edge (2 * i + 1)) as [-> | Hnewodd].
              ** left; reflexivity.
              ** destruct (Z.eq_dec edge (2 * i)) as [-> | Hneweven].
                 --- rewrite Hsrc_even in Hs. exfalso. apply Hneq. exact Hs.
                 --- right. apply Hmem. split; [lia|exact Hs].
      * exists es.
        repeat apply conj.
        -- subst hs'.
           rewrite Znth_replace_Znth_Diff by
             (try rewrite Zlength_replace_Znth__forward_star_build_step; try rewrite Hhs; lia).
           rewrite Znth_replace_Znth_Diff; try lia. exact Hchain'.
        -- exact Hnodup.
        -- intros edge. split.
           ++ intro Hold. apply Hmem in Hold. destruct Hold as [Hb Hs]. split; [lia|exact Hs].
           ++ intros [Hb Hs].
              destruct (Z.eq_dec edge (2 * i + 1)) as [-> | Hnewodd].
              ** rewrite Hsrc_odd in Hs. exfalso. apply Hudst. symmetry; exact Hs.
              ** destruct (Z.eq_dec edge (2 * i)) as [-> | Hneweven].
                 --- rewrite Hsrc_even in Hs. exfalso. apply Husrc. symmetry; exact Hs.
                 --- apply Hmem. split; [lia|exact Hs].
Qed.

Lemma proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_4_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColoursInitialised. intros; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = m) by lia. subst i. exact PreH15.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_3 : solver_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = m) by lia. subst i. exact PreH14.
Qed.







Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_1 : solver_entail_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColoursInitialised in *. intros j Hj.
  destruct (Z.eq_dec j v) as [Heq | Hneq].
  - subst j. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH17. lia.
Qed.

Lemma proof_of_solver_entail_wit_6_split_goal_2 : solver_entail_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth__forward_star_build_step. assumption.
Qed.

Lemma proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_1 : solver_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_2 : solver_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply max_imposters_on_empty__outer_loop_entry; try lia.
  - intros local_v Hv. apply PreH17; lia.
  - intros i Hi.
  pose proof (PreH10 i ltac:(lia)) as Hb.
  assert (Hd : Znth i comments inhabitant = comment_at comments i).
  { unfold comment_at, Znth. apply nth_indep.
    replace (length comments) with (Z.to_nat (Zlength comments)) by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
    apply (proj1 (Z2Nat.inj_lt i (Zlength comments) ltac:(lia) (Zlength_nonneg comments))).
    lia. }
  rewrite Hd in Hb.
  destruct (comment_at comments i) as [[u local_v] w]; simpl in Hb.
  intuition lia.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_3 : solver_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColouredClosed. intros i Hi.
  pose proof (PreH10 i ltac:(lia)) as Hb.
  assert (Hd : Znth i comments inhabitant = comment_at comments i).
  { unfold comment_at, Znth. apply nth_indep.
    replace (length comments) with (Z.to_nat (Zlength comments)) by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
    apply (proj1 (Z2Nat.inj_lt i (Zlength comments) ltac:(lia) (Zlength_nonneg comments))).
    lia. }
  rewrite Hd in Hb.
  destruct (comment_at comments i) as [[u comment_vertex] w]; simpl in Hb.
  assert (Hu : Znth u cs 0 = -1) by (apply PreH17; intuition lia).
  assert (Hv : Znth comment_vertex cs 0 = -1) by (apply PreH17; intuition lia).
  rewrite Hu, Hv. tauto.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_4 : solver_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ParityRespected. intros i Hi.
  pose proof (PreH10 i ltac:(lia)) as Hb.
  assert (Hd : Znth i comments inhabitant = comment_at comments i).
  { unfold comment_at, Znth. apply nth_indep.
    replace (length comments) with (Z.to_nat (Zlength comments)) by (rewrite Zlength_correct, Nat2Z.id; reflexivity).
    apply (proj1 (Z2Nat.inj_lt i (Zlength comments) ltac:(lia) (Zlength_nonneg comments))).
    lia. }
  rewrite Hd in Hb.
  destruct (comment_at comments i) as [[u comment_vertex] w]; simpl in Hb.
  assert (Hu : Znth u cs 0 = -1) by (apply PreH17; intuition lia).
  rewrite Hu. tauto.
Qed.

Lemma proof_of_solver_entail_wit_7_split_goal_5 : solver_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ColourValues. split; [exact PreH15 |].
  intros local_v Hv. left. apply PreH17; lia.
Qed.











Lemma proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_7_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists hs ns ts ws cs (replace_Znth s 0 cs) (replace_Znth 0 s ks) (@nil Z).
  assert (Hlen : Zlength cs = n + 1) by exact (proj1 PreH18).
  assert (Hminus : Znth s cs 0 = -1).
  { destruct PreH18 as [_ Hvalues]. specialize (Hvalues s ltac:(lia)). intuition lia. }
  split_pure_spatial.
  { cancel (IntArray.full stack_ (n + 1) (replace_Znth 0 s ks)).
    cancel (IntArray.full color (n + 1) (replace_Znth s 0 cs)).
    cancel (IntArray.full comment_u m comment_sources).
    cancel (IntArray.full comment_v m comment_targets).
    cancel (IntArray.full comment_diff m comment_kinds).
    cancel (IntArray.full head (n + 1) hs).
    cancel (IntArray.full nxt (2 * m) ns).
    cancel (IntArray.full to (2 * m) ts).
    cancel (IntArray.full wt (2 * m) ws). }
  split_pures; dump_pre_spatial; try assumption; try lia.
  - intros j Hj. assert (j = 0) by lia. subst j.
    rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Zlength_replace_Znth. exact PreH23.
  - rewrite Znth_replace_Znth_Same by lia. lia.
  - apply singleton_component_frontier_strong__outer_loop_entry; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_9_1 : solver_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hu : 1 <= Znth (top - 1) ks 0 <= n).
  { apply PreH20. lia. }
  pose proof (component_frontier_pop_to_scan__frontier_pop_to_scan
    n comments before cs finished ks c0 c1 0 top hs ns ts ws m
    ltac:(lia) PreH22 ltac:(lia) PreH33 ltac:(auto) PreH1 PreH30 PreH6 PreH31)
    as [Hscan Hcount].
  simpl in Hscan.
  pose proof PreH32 as [Hheads Hedges].
  pose proof (Hheads _ Hu) as Hhead.
  assert (Hedge : Znth (Znth (top - 1) ks 0) hs 0 <> -1 ->
    ((((1 <= Znth (Znth (Znth (top - 1) ks 0) hs 0) ts 0 /\
      Znth (Znth (Znth (top - 1) ks 0) hs 0) ts 0 <= n) /\
      (Znth (Znth (Znth (top - 1) ks 0) hs 0) ws 0 = 0 \/
       Znth (Znth (Znth (top - 1) ks 0) hs 0) ws 0 = 1)) /\
      -1 <= Znth (Znth (Znth (top - 1) ks 0) hs 0) ns 0) /\
      Znth (Znth (Znth (top - 1) ks 0) hs 0) ns 0 < 2 * m)).
  { intro Hne. specialize (Hedges (Znth (Znth (top - 1) ks 0) hs 0) ltac:(lia)). tauto. }
  Left.
  Exists hs ns ts ws before cs ks finished.
  split_pure_spatial.
  - cancel (IntArray.full head (n + 1) hs).
    cancel (IntArray.full color (n + 1) cs).
    cancel (IntArray.full stack_ (n + 1) ks).
    cancel (IntArray.full comment_u m comment_sources).
    cancel (IntArray.full comment_v m comment_targets).
    cancel (IntArray.full comment_diff m comment_kinds).
    cancel (IntArray.full nxt (2 * m) ns).
    cancel (IntArray.full to (2 * m) ts).
    cancel (IntArray.full wt (2 * m) ws).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros j Hj. apply PreH20. lia.
Qed.

Lemma proof_of_solver_entail_wit_9_2 : solver_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hu : 1 <= Znth (top - 1) ks 0 <= n).
  { apply PreH20. lia. }
  assert (Hcolor : Znth (Znth (top - 1) ks 0) cs 0 = 1).
  { pose proof (proj1 PreH30) as [Hvalues [Hnew Hrest]].
    destruct Hnew as [Hnd [Hall [Hiff Hsame]]].
    assert (Hin : In (Znth (top - 1) ks 0) (finished ++ sublist 0 top ks)).
    { apply in_or_app. right.
      eapply Permutation_in.
      - apply Permutation_sym. apply sublist_pop_permutation__frontier_pop_to_scan. lia.
      - left. reflexivity. }
    pose proof (proj1 (Hiff _ Hu) Hin) as [Hbefore Hcoloured].
    destruct Hvalues as [Hlen Hvalues].
    specialize (Hvalues _ Hu). lia. }
  pose proof (component_frontier_pop_to_scan__frontier_pop_to_scan
    n comments before cs finished ks c0 c1 1 top hs ns ts ws m
    ltac:(lia) PreH22 ltac:(lia) PreH33 ltac:(auto) Hcolor PreH30 PreH6 PreH31)
    as [Hscan Hcount].
  simpl in Hscan.
  pose proof PreH32 as [Hheads Hedges].
  pose proof (Hheads _ Hu) as Hhead.
  assert (Hedge : Znth (Znth (top - 1) ks 0) hs 0 <> -1 ->
    ((((1 <= Znth (Znth (Znth (top - 1) ks 0) hs 0) ts 0 /\
      Znth (Znth (Znth (top - 1) ks 0) hs 0) ts 0 <= n) /\
      (Znth (Znth (Znth (top - 1) ks 0) hs 0) ws 0 = 0 \/
       Znth (Znth (Znth (top - 1) ks 0) hs 0) ws 0 = 1)) /\
      -1 <= Znth (Znth (Znth (top - 1) ks 0) hs 0) ns 0) /\
      Znth (Znth (Znth (top - 1) ks 0) hs 0) ns 0 < 2 * m)).
  { intro Hne. specialize (Hedges (Znth (Znth (top - 1) ks 0) hs 0) ltac:(lia)). tauto. }
  Right.
  Exists hs ns ts ws before cs ks finished.
  split_pure_spatial.
  - cancel (IntArray.full head (n + 1) hs).
    cancel (IntArray.full color (n + 1) cs).
    cancel (IntArray.full stack_ (n + 1) ks).
    cancel (IntArray.full comment_u m comment_sources).
    cancel (IntArray.full comment_v m comment_targets).
    cancel (IntArray.full comment_diff m comment_kinds).
    cancel (IntArray.full nxt (2 * m) ns).
    cancel (IntArray.full to (2 * m) ts).
    cancel (IntArray.full wt (2 * m) ws).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros j Hj. apply PreH20. lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_1 : solver_entail_wit_10_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  eapply (scan_conflict_spec__scan_conflict n m comments hs ns ts ws before cs finished (sublist 0 top ks) u e c0 c1); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_2 : solver_entail_wit_10_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  destruct Hwt as [Hwt | Hwt]; rewrite Hwt; cbn; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1_split_goal_3 : solver_entail_wit_10_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  destruct Hwt as [Hwt | Hwt]; rewrite Hwt; cbn; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_1 : solver_entail_wit_10_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_10_1_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_1 : solver_entail_wit_10_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  eapply (scan_conflict_spec__scan_conflict n m comments hs ns ts ws before cs finished (sublist 0 top ks) u e c0 c1); eauto; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_2 : solver_entail_wit_10_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  destruct Hwt as [Hwt | Hwt]; rewrite Hwt; cbn; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_2_split_goal_3 : solver_entail_wit_10_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH27 PreH3) as Hedges.
  destruct Hedges as [[[Hdst Hwt] Hnextlo] Hnexthi].
  destruct Hwt as [Hwt | Hwt]; rewrite Hwt; cbn; lia.
Qed.

Lemma proof_of_solver_entail_wit_10_2 : solver_entail_wit_10_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_10_2_split_goal_3.
Qed.

Lemma proof_of_solver_entail_wit_11_1 : solver_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : 0 <= e < 2 * m) by lia.
  assert (Htop : top < n) by (apply PreH27; auto).
  pose proof (component_scan_advance_new_stack__scan_edge_transitions
    n m comments hs ns ts ws before cs finished
    ks u e c0 c1 top PreH7 He ltac:(lia) PreH1 ltac:(lia)
    PreH39 PreH40 PreH38) as Hscan.
  pose proof (proj2 PreH40 e He) as [Hnext [Hdst Hwt]].
  assert (Hnextfacts : Znth e ns 0 <> -1 ->
    1 <= Znth (Znth e ns 0) ts 0 <= n /\
    (Znth (Znth e ns 0) ws 0 = 0 \/ Znth (Znth e ns 0) ws 0 = 1) /\
    -1 <= Znth (Znth e ns 0) ns 0 < 2 * m).
  { intro Hne. pose proof (proj2 PreH40 (Znth e ns 0) ltac:(lia)). tauto. }
  assert (Hcap : top + 1 < n).
  { eapply component_scan_pending_top_lt__scan_edge_transitions;
      try exact Hscan; try rewrite Zlength_replace_Znth; lia. }
  assert (Hcslen : Zlength cs = n + 1).
  { exact (proj1 (proj1 (proj1 PreH38))). }
  assert (Hfresh : Znth (Znth e ts 0) cs 0 = -1).
  { pose proof (proj2 (proj1 (proj1 PreH38)) (Znth e ts 0) Hdst). lia. }
  assert (Hune : u <> Znth e ts 0) by (intro E; rewrite E in PreH18; lia).
  assert (Hsne : s <> Znth e ts 0) by (intro E; rewrite E in PreH37; contradiction).
  assert (Huc : Znth u (replace_Znth (Znth e ts 0)
    (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs) 0 = 0).
  { rewrite Znth_replace_Znth_Diff by lia. exact PreH18. }
  assert (Hsc : Znth s (replace_Znth (Znth e ts 0)
    (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs) 0 <> -1).
  { rewrite Znth_replace_Znth_Diff by lia. exact PreH37. }
  assert (Hstack : forall j, 0 <= j < top + 1 ->
    1 <= Znth j (replace_Znth top (Znth e ts 0) ks) 0 <= n).
  { intros j Hj. destruct (Z.eq_dec j top) as [->|Hne].
    - rewrite Znth_replace_Znth_Same by lia. exact Hdst.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH28. lia. }
  Left.
  Exists hs ns ts ws before
    (replace_Znth (Znth e ts 0) (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs)
    (replace_Znth top (Znth e ts 0) ks) finished.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia;
    try (rewrite Zlength_replace_Znth; assumption);
    try (intros; specialize (Hnextfacts H0); tauto).
Qed.

Lemma proof_of_solver_entail_wit_11_2 : solver_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : 0 <= e < 2 * m) by lia.
  assert (Htop : top < n) by (apply PreH27; auto).
  pose proof (component_scan_advance_new_stack__scan_edge_transitions
    n m comments hs ns ts ws before cs finished
    ks u e c0 c1 top PreH7 He ltac:(lia) PreH1 ltac:(lia)
    PreH39 PreH40 PreH38) as Hscan.
  pose proof (proj2 PreH40 e He) as [Hnext [Hdst Hwt]].
  assert (Hnextfacts : Znth e ns 0 <> -1 ->
    1 <= Znth (Znth e ns 0) ts 0 <= n /\
    (Znth (Znth e ns 0) ws 0 = 0 \/ Znth (Znth e ns 0) ws 0 = 1) /\
    -1 <= Znth (Znth e ns 0) ns 0 < 2 * m).
  { intro Hne. pose proof (proj2 PreH40 (Znth e ns 0) ltac:(lia)). tauto. }
  assert (Hcap : top + 1 < n).
  { eapply component_scan_pending_top_lt__scan_edge_transitions;
      try exact Hscan; try rewrite Zlength_replace_Znth; lia. }
  assert (Hcslen : Zlength cs = n + 1).
  { exact (proj1 (proj1 (proj1 PreH38))). }
  assert (Hfresh : Znth (Znth e ts 0) cs 0 = -1).
  { pose proof (proj2 (proj1 (proj1 PreH38)) (Znth e ts 0) Hdst). lia. }
  assert (Hune : u <> Znth e ts 0) by (intro E; rewrite E in PreH18; lia).
  assert (Hsne : s <> Znth e ts 0) by (intro E; rewrite E in PreH37; contradiction).
  assert (Huc : Znth u (replace_Znth (Znth e ts 0)
    (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs) 0 = 1).
  { rewrite Znth_replace_Znth_Diff by lia. exact PreH18. }
  assert (Hsc : Znth s (replace_Znth (Znth e ts 0)
    (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs) 0 <> -1).
  { rewrite Znth_replace_Znth_Diff by lia. exact PreH37. }
  assert (Hstack : forall j, 0 <= j < top + 1 ->
    1 <= Znth j (replace_Znth top (Znth e ts 0) ks) 0 <= n).
  { intros j Hj. destruct (Z.eq_dec j top) as [->|Hne].
    - rewrite Znth_replace_Znth_Same by lia. exact Hdst.
    - rewrite Znth_replace_Znth_Diff by lia. apply PreH28. lia. }
  Right.
  Exists hs ns ts ws before
    (replace_Znth (Znth e ts 0) (Z.lxor (Znth u cs 0) (Znth e ws 0)) cs)
    (replace_Znth top (Znth e ts 0) ks) finished.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia;
    try (rewrite Zlength_replace_Znth; assumption);
    try (intros; specialize (Hnextfacts H0); tauto).
Qed.

Lemma proof_of_solver_entail_wit_11_3 : solver_entail_wit_11_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : 0 <= e < 2 * m) by lia.
  pose proof PreH40 as Hfs.
  unfold ForwardStar in Hfs.
  destruct Hfs as [_ [_ [_ [_ [_ [_ [Hedges _]]]]]]].
  destruct (Hedges e He) as [Hdst Hwt].
  pose proof (component_scan_advance_existing__scan_edge_transitions
    n comments ns before cs finished (sublist 0 top ks)
    u e c0 c1 ts ws PreH3 ltac:(lia) Hdst Hwt ltac:(lia)
    PreH1 PreH39) as Hscan.
  pose proof (proj2 PreH41 e He) as [Hnext _].
  assert (Hnextfacts : Znth e ns 0 <> -1 ->
    1 <= Znth (Znth e ns 0) ts 0 <= n /\
    (Znth (Znth e ns 0) ws 0 = 0 \/ Znth (Znth e ns 0) ws 0 = 1) /\
    -1 <= Znth (Znth e ns 0) ns 0 < 2 * m).
  { intro Hne. pose proof (proj2 PreH41 (Znth e ns 0) ltac:(lia)). tauto. }
  assert (Hcap : top < n).
  { eapply component_scan_pending_top_lt__scan_edge_transitions;
      try exact Hscan; try exact PreH31; lia. }
  Left.
  Exists hs ns ts ws before cs ks finished.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia;
    try (intros; specialize (Hnextfacts H0); tauto).
Qed.

Lemma proof_of_solver_entail_wit_11_4 : solver_entail_wit_11_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (He : 0 <= e < 2 * m) by lia.
  pose proof PreH40 as Hfs.
  unfold ForwardStar in Hfs.
  destruct Hfs as [_ [_ [_ [_ [_ [_ [Hedges _]]]]]]].
  destruct (Hedges e He) as [Hdst Hwt].
  pose proof (component_scan_advance_existing__scan_edge_transitions
    n comments ns before cs finished (sublist 0 top ks)
    u e c0 c1 ts ws PreH3 ltac:(lia) Hdst Hwt ltac:(lia)
    PreH1 PreH39) as Hscan.
  pose proof (proj2 PreH41 e He) as [Hnext _].
  assert (Hnextfacts : Znth e ns 0 <> -1 ->
    1 <= Znth (Znth e ns 0) ts 0 <= n /\
    (Znth (Znth e ns 0) ws 0 = 0 \/ Znth (Znth e ns 0) ws 0 = 1) /\
    -1 <= Znth (Znth e ns 0) ns 0 < 2 * m).
  { intro Hne. pose proof (proj2 PreH41 (Znth e ns 0) ltac:(lia)). tauto. }
  assert (Hcap : top < n).
  { eapply component_scan_pending_top_lt__scan_edge_transitions;
      try exact Hscan; try exact PreH31; lia. }
  Right.
  Exists hs ns ts ws before cs ks finished.
  split_pure_spatial; [repeat progress cancel |].
  split_pures; dump_pre_spatial; try assumption; try lia;
    try (intros; specialize (Hnextfacts H0); tauto).
Qed.

Lemma proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e.
  pose proof (component_scan_done__scan_and_component_closure
    n comments ns before cs finished (sublist 0 top ks)
    u c0 c1 PreH37) as Hfrontier.
  Exists hs ns ts ws before cs ks (finished ++ u :: nil).
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; assumption].
Qed.

Lemma proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst e.
  pose proof (component_scan_done__scan_and_component_closure
    n comments ns before cs finished (sublist 0 top ks)
    u c0 c1 PreH37) as Hfrontier.
  Exists hs ns ts ws before cs ks (finished ++ u :: nil).
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; assumption].
Qed.

Lemma proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst top.
  rewrite Zsublist_nil in PreH29 by lia.
  pose proof (component_frontier_complete__scan_and_component_closure
    n m comments hs ns ts ws before cs finished
    c0 c1 PreH5 PreH30 PreH31 PreH23 PreH24 PreH29) as Hcomplete.
  Exists hs ns ts ws before cs ks finished.
  split_pure_spatial; [repeat progress cancel | split_pures; dump_pre_spatial; first [assumption | lia]].
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_1 : solver_entail_wit_14_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[[Hvalues [Hnew Hrest]] Hcomplete] Hlocal].
  unfold NewColourSet in Hnew.
  destruct Hnew as [Hnd [Hbounds [Hnewiff Hsame]]].
  destruct (Z.eq_dec v s) as [-> | Hneq].
  - exact PreH27.
  - assert (Hv_old : Znth v before 0 <> -1) by (apply PreH25; lia).
    assert (Hout : ~ In v (vertices ++ nil)).
    { intro Hin. apply (proj1 (Hnewiff v ltac:(lia))) in Hin. tauto. }
    rewrite (Hsame v ltac:(lia) Hout).
    exact Hv_old.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_2 : solver_entail_wit_14_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  specialize (Hlift total PreH24).
  rewrite Z.max_l in Hlift by lia.
  exact Hlift.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_3 : solver_entail_wit_14_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  exact Hclosed.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_4 : solver_entail_wit_14_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  exact Hpar.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_5 : solver_entail_wit_14_1_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[[Hvalues Hfront] Hcomplete] Hlocal].
  exact Hvalues.
Qed.

Lemma proof_of_solver_entail_wit_14_1_split_goal_6 : solver_entail_wit_14_1_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  specialize (Hlift total PreH24).
  rewrite Z.max_l in Hlift by lia.
  eapply MaxImpostersOn_upper_bound__outer_loop_component_commit.
  exact Hlift.
Qed.













Lemma proof_of_solver_entail_wit_14_1 : solver_entail_wit_14_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_14_1_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_1 : solver_entail_wit_14_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[[Hvalues [Hnew Hrest]] Hcomplete] Hlocal].
  unfold NewColourSet in Hnew.
  destruct Hnew as [Hnd [Hbounds [Hnewiff Hsame]]].
  destruct (Z.eq_dec v s) as [-> | Hneq].
  - exact PreH27.
  - assert (Hv_old : Znth v before 0 <> -1) by (apply PreH25; lia).
    assert (Hout : ~ In v (vertices ++ nil)).
    { intro Hin. apply (proj1 (Hnewiff v ltac:(lia))) in Hin. tauto. }
    rewrite (Hsame v ltac:(lia) Hout).
    exact Hv_old.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_2 : solver_entail_wit_14_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  specialize (Hlift total PreH24).
  rewrite Z.max_r in Hlift by lia.
  exact Hlift.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_3 : solver_entail_wit_14_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  exact Hclosed.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_4 : solver_entail_wit_14_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  exact Hpar.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_5 : solver_entail_wit_14_2_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[[Hvalues Hfront] Hcomplete] Hlocal].
  exact Hvalues.
Qed.

Lemma proof_of_solver_entail_wit_14_2_split_goal_6 : solver_entail_wit_14_2_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH28 as [[Hfront [Hpar [Hclosed Hlift]]] Hlocal].
  specialize (Hlift total PreH24).
  rewrite Z.max_r in Hlift by lia.
  eapply MaxImpostersOn_upper_bound__outer_loop_component_commit.
  exact Hlift.
Qed.













Lemma proof_of_solver_entail_wit_14_2 : solver_entail_wit_14_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_5.
  - Goal_apply proof_of_solver_entail_wit_14_2_split_goal_6.
Qed.

Lemma proof_of_solver_entail_wit_15_split_goal_1 : solver_entail_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  eapply max_imposters_on_total_implies_spec__final_specification with (cs := cs).
  - exact PreH13.
  - intros v Hv. apply PreH21. lia.
  - intros q Hq. specialize (PreH10 q ltac:(lia)).
    rewrite (Znth_indep comments q inhabitant (0, 0, 0) Hq) in PreH10.
    unfold comment_at.
    destruct (Znth q comments (0, 0, 0)) as [[a b] c].
    simpl in PreH10. intuition lia.
  - exact PreH20.
Qed.

Lemma proof_of_solver_entail_wit_15 : solver_entail_wit_15.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_15_split_goal_1.
Qed.

Lemma proof_of_solver_return_wit_1_split_goal_spatial : solver_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_u m comment_sources).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_v m comment_targets).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_diff m comment_kinds).
  sep_apply_l_atomic (IntArray.full_to_full_shape head (n + 1) hs).
  sep_apply_l_atomic (IntArray.full_to_full_shape nxt (2 * m) ns).
  sep_apply_l_atomic (IntArray.full_to_full_shape to (2 * m) ts).
  sep_apply_l_atomic (IntArray.full_to_full_shape wt (2 * m) ws).
  sep_apply_l_atomic (IntArray.full_to_full_shape color (n + 1) cs).
  sep_apply_l_atomic (IntArray.full_to_full_shape stack_ (n + 1) ks).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_1 : solver_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_1_split_goal_spatial.
Qed.

Lemma proof_of_solver_return_wit_2_split_goal_spatial : solver_return_wit_2_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_u m comment_sources).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_v m comment_targets).
  sep_apply_l_atomic (IntArray.full_to_full_shape comment_diff m comment_kinds).
  sep_apply_l_atomic (IntArray.full_to_full_shape head (n + 1) hs).
  sep_apply_l_atomic (IntArray.full_to_full_shape nxt (2 * m) ns).
  sep_apply_l_atomic (IntArray.full_to_full_shape to (2 * m) ts).
  sep_apply_l_atomic (IntArray.full_to_full_shape wt (2 * m) ws).
  sep_apply_l_atomic (IntArray.full_to_full_shape color (n + 1) cs).
  sep_apply_l_atomic (IntArray.full_to_full_shape stack_ (n + 1) ks).
  cancel.
Qed.

Lemma proof_of_solver_return_wit_2 : solver_return_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_return_wit_2_split_goal_spatial.
Qed.


Lemma verified_solver_entail_wit_14_3 : solver_entail_wit_14_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists hs ns ts ws cs ks.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros v Hv. destruct (Z.eq_dec v s) as [->|Hneq].
    + lia.
    + apply PreH22. lia.
Qed.
