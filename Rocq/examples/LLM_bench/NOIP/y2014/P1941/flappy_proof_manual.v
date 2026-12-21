From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Import flappy_c_program flappy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2014.P1941 Require Import flappy_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2014.P1941.flappy_lib.
Local Open Scope sac.

Lemma proof_of_flappy_step_safety_wit_11_split_goal_1 : flappy_step_safety_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength cur (m + 1)
    (replace_Znth m (Znth h lp 0 + 1) lc)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  dump_pre_spatial.
  specialize (PreH17 h ltac:(lia)).
  specialize (PreH18 h ltac:(lia)).
  destruct (Z.eq_dec m h) as [E|E].
  - subst h. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_flappy_step_safety_wit_11_split_goal_2 : flappy_step_safety_wit_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength cur (m + 1)
    (replace_Znth m (Znth h lp 0 + 1) lc)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  dump_pre_spatial.
  specialize (PreH17 h ltac:(lia)).
  specialize (PreH18 h ltac:(lia)).
  destruct (Z.eq_dec m h) as [E|E].
  - subst h. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_flappy_step_safety_wit_11 : flappy_step_safety_wit_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_safety_wit_11_split_goal_1.
  - Goal_apply proof_of_flappy_step_safety_wit_11_split_goal_2.
Qed.

Lemma proof_of_flappy_step_safety_wit_13_split_goal_1 : flappy_step_safety_wit_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength cur (m + 1)
    (replace_Znth (h + up) (Znth h lp 0 + 1) lc)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  dump_pre_spatial.
  specialize (PreH18 h ltac:(lia)).
  rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_flappy_step_safety_wit_13_split_goal_2 : flappy_step_safety_wit_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength cur (m + 1)
    (replace_Znth (h + up) (Znth h lp 0 + 1) lc)).
  Intros_p Hlen.
  rewrite Zlength_replace_Znth in Hlen.
  dump_pre_spatial.
  specialize (PreH18 h ltac:(lia)).
  rewrite Znth_replace_Znth_Diff by lia. lia.
Qed.

Lemma proof_of_flappy_step_safety_wit_13 : flappy_step_safety_wit_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_safety_wit_13_split_goal_1.
  - Goal_apply proof_of_flappy_step_safety_wit_13_split_goal_2.
Qed.

Lemma proof_of_flappy_step_entail_wit_1_split_goal_1 : flappy_step_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto); auto.
Qed.

Lemma proof_of_flappy_step_entail_wit_1 : flappy_step_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_2_split_goal_1 : flappy_step_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  destruct (Z.eq_dec q h) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH18; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_2_split_goal_2 : flappy_step_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  destruct (Z.eq_dec q h) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH17; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_2 : flappy_step_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_2_split_goal_2.
Qed.

Lemma proof_of_flappy_step_entail_wit_3_split_goal_1 : flappy_step_entail_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH18 by lia. apply flappy_flap_empty__step_setup; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_3 : flappy_step_entail_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_3_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_1_split_goal_1 : flappy_step_entail_wit_4_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_1_split_goal_2 : flappy_step_entail_wit_4_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_1_split_goal_3 : flappy_step_entail_wit_4_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_1 : flappy_step_entail_wit_4_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_1_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_1_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_1_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_2_split_goal_1 : flappy_step_entail_wit_4_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_2_split_goal_2 : flappy_step_entail_wit_4_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_2_split_goal_3 : flappy_step_entail_wit_4_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_2 : flappy_step_entail_wit_4_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_2_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_2_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_2_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_3_split_goal_1 : flappy_step_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_3_split_goal_2 : flappy_step_entail_wit_4_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_3_split_goal_3 : flappy_step_entail_wit_4_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_3 : flappy_step_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_3_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_3_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_3_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_4_split_goal_1 : flappy_step_entail_wit_4_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_4_split_goal_2 : flappy_step_entail_wit_4_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_4_split_goal_3 : flappy_step_entail_wit_4_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_4 : flappy_step_entail_wit_4_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_4_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_4_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_4_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_5_split_goal_1 : flappy_step_entail_wit_4_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_5_split_goal_2 : flappy_step_entail_wit_4_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_5_split_goal_3 : flappy_step_entail_wit_4_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_5 : flappy_step_entail_wit_4_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_5_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_5_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_5_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_6_split_goal_1 : flappy_step_entail_wit_4_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_6_split_goal_2 : flappy_step_entail_wit_4_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_6_split_goal_3 : flappy_step_entail_wit_4_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  repeat match goal with
  | |- context [Znth 0 (replace_Znth ?idx ?value ?xs) 0] =>
      rewrite (Znth_replace_Znth_Diff 0 xs idx 0 value)
        by (rewrite ?Zlength_replace_Znth; lia)
  end.
  assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_6 : flappy_step_entail_wit_4_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_6_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_4_6_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_4_6_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_7_split_goal_1 : flappy_step_entail_wit_4_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_7 : flappy_step_entail_wit_4_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_7_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_8_split_goal_1 : flappy_step_entail_wit_4_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyFlapMinimum _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_flap_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_4_8 : flappy_step_entail_wit_4_8.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_4_8_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_5_split_goal_1 : flappy_step_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply flappy_flap_to_move__step_setup; [assumption|].
  assert (h = m+1) by lia. subst h. apply PreH19. assumption.
Qed.

Lemma proof_of_flappy_step_entail_wit_5 : flappy_step_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_1_split_goal_1 : flappy_step_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyMoveMinimum _ _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_move_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_1_split_goal_2 : flappy_step_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlp : forall z, 0 <= z <= m -> 0 <= Znth z lp 0 <= 1000000000) by assumption.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  pose proof (Hlp h ltac:(lia)) as Hph.
  pose proof (Hlc h ltac:(lia)) as Hch.
  pose proof (Hlc q ltac:(lia)) as Hcq.
  pose proof (Hlc m ltac:(lia)) as Hcm.
  try pose proof (Hlc (h + up) ltac:(lia)) as Hct.
  try pose proof (Hlc (h - down) ltac:(lia)) as Hcd.
  repeat rewrite flappy_lookup_replace__relaxation in *
    by (rewrite ?Zlength_replace_Znth; lia).
  repeat match goal with
  | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
  end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_1_split_goal_3 : flappy_step_entail_wit_6_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in PreH2.
  rewrite Znth_replace_Znth_Diff by lia.
  exact PreH17.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_1 : flappy_step_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_6_1_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_6_1_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_2_split_goal_1 : flappy_step_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  match goal with
  | |- FlappyMoveMinimum _ _ _ _ _ _ (Znth _ ?newtable 0) =>
    eapply flappy_move_advance__relaxation
      with (old := fun x => Znth x lc 0) (fresh := fun x => Znth x newtable 0)
  end.
  - lia.
  - lia.
  - eassumption.
  - intros x Hx. cbn beta.
    repeat rewrite flappy_lookup_replace__relaxation in *
      by (rewrite ?Zlength_replace_Znth; lia).
    repeat match goal with
    | |- context [Z.min ?a ?b] =>
      let He := fresh "Hmin" in
      destruct (Z.min_spec a b) as [[? He]|[? He]]; rewrite He in *
    end;
    repeat match goal with
    | |- context [Z.eq_dec ?a ?b] => destruct (Z.eq_dec a b)
    end; subst; simpl in *;
    repeat match goal with
    | Hdec : context [Z.eq_dec ?a ?b] |- _ => destruct (Z.eq_dec a b)
    end; subst; simpl in *; lia.
  - lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_6_2 : flappy_step_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_6_2_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_7_split_goal_1 : flappy_step_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply flappy_filter_empty__step_setup; [exact PreH16|].
  assert (h = m+1) by lia. subst h. exact PreH19.
Qed.

Lemma proof_of_flappy_step_entail_wit_7 : flappy_step_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_7_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_1_split_goal_1 : flappy_step_entail_wit_8_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  rewrite Znth_replace_Znth_Same in * by lia.
  lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_1_split_goal_2 : flappy_step_entail_wit_8_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  destruct (Z.eq_dec q h) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hlc; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_1_split_goal_3 : flappy_step_entail_wit_8_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  rewrite Znth_replace_Znth_Same in * by lia.
  lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_1 : flappy_step_entail_wit_8_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_1_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_8_1_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_8_1_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_2_split_goal_1 : flappy_step_entail_wit_8_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  rewrite Znth_replace_Znth_Same in * by lia.
  lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_2_split_goal_2 : flappy_step_entail_wit_8_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  destruct (Z.eq_dec q h) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hlc; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_2_split_goal_3 : flappy_step_entail_wit_8_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  rewrite Znth_replace_Znth_Same in * by lia.
  lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_2 : flappy_step_entail_wit_8_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_2_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_8_2_split_goal_2.
  - Goal_apply proof_of_flappy_step_entail_wit_8_2_split_goal_3.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_3_split_goal_1 : flappy_step_entail_wit_8_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace (Znth h lc 0) with (Z.min answer (Znth h lc 0)) by
    (apply Z.min_r; lia).
  eapply flappy_filter_advance__filter_scan.
  - lia.
  - eassumption.
  - eassumption.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; exfalso; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_3 : flappy_step_entail_wit_8_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_3_split_goal_1.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_4_split_goal_1 : flappy_step_entail_wit_8_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  replace answer with (Z.min answer
    (Znth h (replace_Znth h 1000000000 lc) 0)) by
    (rewrite Znth_replace_Znth_Same by lia; apply Z.min_l; lia).
  eapply flappy_filter_advance__filter_scan.
  - lia.
  - eassumption.
  - eassumption.
  - intros. apply Znth_replace_Znth_Diff; lia.
  - intros; exfalso; lia.
  - intros. apply Znth_replace_Znth_Same; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_4_split_goal_2 : flappy_step_entail_wit_8_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  destruct (Z.eq_dec q h) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hlc; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_4 : flappy_step_entail_wit_8_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_4_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_8_4_split_goal_2.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_5_split_goal_1 : flappy_step_entail_wit_8_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zlength_replace_Znth in *.
  replace answer with (Z.min answer
    (Znth h (replace_Znth h 1000000000 lc) 0)) by
    (rewrite Znth_replace_Znth_Same by lia; apply Z.min_l; lia).
  eapply flappy_filter_advance__filter_scan.
  - lia.
  - eassumption.
  - eassumption.
  - intros. apply Znth_replace_Znth_Diff; lia.
  - intros; exfalso; lia.
  - intros. apply Znth_replace_Znth_Same; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_5_split_goal_2 : flappy_step_entail_wit_8_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  assert (Hlc : forall z, 0 <= z <= m -> 0 <= Znth z lc 0 <= 1000000000) by assumption.
  destruct (Z.eq_dec q h) as [Heq|Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply Hlc; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_5 : flappy_step_entail_wit_8_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_5_split_goal_1.
  - Goal_apply proof_of_flappy_step_entail_wit_8_5_split_goal_2.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_6_split_goal_1 : flappy_step_entail_wit_8_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  replace answer with (Z.min answer (Znth h lc 0)) by
    (apply Z.min_l; lia).
  eapply flappy_filter_advance__filter_scan.
  - lia.
  - eassumption.
  - eassumption.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros; exfalso; lia.
Qed.

Lemma proof_of_flappy_step_entail_wit_8_6 : flappy_step_entail_wit_8_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_entail_wit_8_6_split_goal_1.
Qed.

Lemma proof_of_flappy_step_return_wit_1_split_goal_1 : flappy_step_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (h = m+1) by lia. subst h. exact PreH18.
Qed.

Lemma proof_of_flappy_step_return_wit_1 : flappy_step_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_step_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_flappy_entail_wit_1_split_goal_1 : flappy_entail_wit_1_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia).
Qed.

Lemma proof_of_flappy_entail_wit_1_split_goal_2 : flappy_entail_wit_1_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia).
 exact (proj2 (PreH12 q H)).
Qed.

Lemma proof_of_flappy_entail_wit_1_split_goal_3 : flappy_entail_wit_1_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia).
 rewrite flappy_replace_length__program_initialization in PreH6.
 destruct (Z.eq_dec q 0) as [->|Hq0].
 - rewrite Znth_replace_Znth_Same by lia. lia.
 - rewrite Znth_replace_Znth_Diff by lia.
   rewrite (proj1 (PreH12 q H)). lia.
Qed.

Lemma proof_of_flappy_entail_wit_1_split_goal_4 : flappy_entail_wit_1_split_goal_4.
Proof.
 LLM_pre_process ltac:(lia).
 rewrite flappy_replace_length__program_initialization in PreH6.
 rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.

Lemma proof_of_flappy_entail_wit_1 : flappy_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_flappy_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_flappy_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_flappy_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_flappy_entail_wit_2_split_goal_1 : flappy_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  destruct (Z.eq_dec q h) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH18; lia.
Qed.

Lemma proof_of_flappy_entail_wit_2_split_goal_2 : flappy_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat rewrite Zlength_replace_Znth in *.
  destruct (Z.eq_dec q h) as [Heq | Hneq].
  - subst q. rewrite Znth_replace_Znth_Same by lia. lia.
  - rewrite Znth_replace_Znth_Diff by lia. apply PreH16; lia.
Qed.

Lemma proof_of_flappy_entail_wit_2_split_goal_3 : flappy_entail_wit_2_split_goal_3.
Proof.
 LLM_pre_process ltac:(lia).
 rewrite flappy_replace_length__program_initialization in PreH6.
 rewrite Znth_replace_Znth_Diff by lia. exact PreH15.
Qed.

Lemma proof_of_flappy_entail_wit_2 : flappy_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_flappy_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_flappy_entail_wit_2_split_goal_3.
Qed.

Lemma proof_of_flappy_entail_wit_3 : flappy_entail_wit_3.
Proof.
 LLM_pre_process ltac:(lia).
 assert (h = m+1) by lia. subst h.
 Left.
 Exists a b0 (m+1) 0 0 0 0.
 split_pure_spatial.
 - cancel (IntArray.full work_a (m+1) a).
   cancel (IntArray.full work_b (m+1) b0).
   repeat match goal with |- (?P ** _) |-- _ => cancel P end.
   cancel (out_value # Int |->_).
 - split_pures; dump_pre_spatial; try lia; try assumption.
   + symmetry. apply flappy_pipes_zero__program_initialization.
   + intros q Hq. specialize (PreH11 q Hq). lia.
   + apply flappy_prefix_zero__program_initialization; try lia; try assumption.
     intros h Hh. apply PreH12. lia.
Qed.

Lemma proof_of_flappy_entail_wit_4_1 : flappy_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HPnew: FlappyPrefixOpt xs ys ls hs lc m (i+1) retval).
  { eapply flappy_prefix_step__trajectory_transition; eauto; lia. }
  pose proof (flappy_pipes_step__trajectory_transition hs m i PreH15) as HPipes.
  assert (HBool: (Z.leb (Znth i hs 0) m)=true) by (apply Z.leb_le; lia).
  rewrite HBool in HPipes.
  replace (1-last) with 1 by lia.
  Right.
  Exists a lc h (i+1) 1 (passed+1) retval.
  split_pure_spatial.
  - cancel (IntArray.full work_a (m+1) a);
    cancel (IntArray.full work_b (m+1) lc);
    cancel (IntArray.full high n hs);
    cancel (IntArray.full low n ls);
    cancel (IntArray.full down n ys);
    cancel (IntArray.full up n xs);
    cancel (( &( "up" )) # Ptr |-> up);
    cancel (( &( "down" )) # Ptr |-> down);
    cancel (( &( "low" )) # Ptr |-> low);
    cancel (( &( "high" )) # Ptr |-> high);
    cancel (( &( "n" )) # Int |-> n);
    cancel (( &( "m" )) # Int |-> m);
    cancel (( &( "work_a" )) # Ptr |-> work_a);
    cancel (( &( "work_b" )) # Ptr |-> work_b);
    cancel (( &( "out_success" )) # Ptr |-> out_success);
    cancel (( &( "out_value" )) # Ptr |-> out_value);
    cancel (( &( "h" )) # Int |-> h);
    cancel (( &( "i" )) # Int |-> (i+1));
    cancel (( &( "last" )) # Int |-> 1);
    cancel (( &( "passed" )) # Int |-> (passed+1));
    cancel (( &( "minimum" )) # Int |-> retval);
    cancel (out_success # Int |->_);
    cancel (out_value # Int |->_).
  - split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_flappy_entail_wit_4_2 : flappy_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HPnew: FlappyPrefixOpt xs ys ls hs lc m (i+1) retval).
  { eapply flappy_prefix_step__trajectory_transition; eauto; lia. }
  pose proof (flappy_pipes_step__trajectory_transition hs m i PreH15) as HPipes.
  assert (HBool: (Z.leb (Znth i hs 0) m)=true) by (apply Z.leb_le; lia).
  rewrite HBool in HPipes.
  replace (1-last) with 0 by lia.
  Left.
  Exists lc b h (i+1) 0 (passed+1) retval.
  split_pure_spatial.
  - cancel (IntArray.full work_a (m+1) lc);
    cancel (IntArray.full work_b (m+1) b);
    cancel (IntArray.full high n hs);
    cancel (IntArray.full low n ls);
    cancel (IntArray.full down n ys);
    cancel (IntArray.full up n xs);
    cancel (( &( "up" )) # Ptr |-> up);
    cancel (( &( "down" )) # Ptr |-> down);
    cancel (( &( "low" )) # Ptr |-> low);
    cancel (( &( "high" )) # Ptr |-> high);
    cancel (( &( "n" )) # Int |-> n);
    cancel (( &( "m" )) # Int |-> m);
    cancel (( &( "work_a" )) # Ptr |-> work_a);
    cancel (( &( "work_b" )) # Ptr |-> work_b);
    cancel (( &( "out_success" )) # Ptr |-> out_success);
    cancel (( &( "out_value" )) # Ptr |-> out_value);
    cancel (( &( "h" )) # Int |-> h);
    cancel (( &( "i" )) # Int |-> (i+1));
    cancel (( &( "last" )) # Int |-> 0);
    cancel (( &( "passed" )) # Int |-> (passed+1));
    cancel (( &( "minimum" )) # Int |-> retval);
    cancel (out_success # Int |->_);
    cancel (out_value # Int |->_).
  - split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_flappy_entail_wit_4_3 : flappy_entail_wit_4_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HPnew: FlappyPrefixOpt xs ys ls hs lc m (i+1) retval).
  { eapply flappy_prefix_step__trajectory_transition; eauto; lia. }
  pose proof (flappy_pipes_step__trajectory_transition hs m i PreH15) as HPipes.
  assert (HBool: (Z.leb (Znth i hs 0) m)=false) by (apply Z.leb_gt; lia).
  rewrite HBool in HPipes.
  replace (1-last) with 1 by lia.
  Right.
  Exists a lc h (i+1) 1 passed retval.
  split_pure_spatial.
  - cancel (IntArray.full work_a (m+1) a);
    cancel (IntArray.full work_b (m+1) lc);
    cancel (IntArray.full high n hs);
    cancel (IntArray.full low n ls);
    cancel (IntArray.full down n ys);
    cancel (IntArray.full up n xs);
    cancel (( &( "up" )) # Ptr |-> up);
    cancel (( &( "down" )) # Ptr |-> down);
    cancel (( &( "low" )) # Ptr |-> low);
    cancel (( &( "high" )) # Ptr |-> high);
    cancel (( &( "n" )) # Int |-> n);
    cancel (( &( "m" )) # Int |-> m);
    cancel (( &( "work_a" )) # Ptr |-> work_a);
    cancel (( &( "work_b" )) # Ptr |-> work_b);
    cancel (( &( "out_success" )) # Ptr |-> out_success);
    cancel (( &( "out_value" )) # Ptr |-> out_value);
    cancel (( &( "h" )) # Int |-> h);
    cancel (( &( "i" )) # Int |-> (i+1));
    cancel (( &( "last" )) # Int |-> 1);
    cancel (( &( "passed" )) # Int |-> passed);
    cancel (( &( "minimum" )) # Int |-> retval);
    cancel (out_success # Int |->_);
    cancel (out_value # Int |->_).
  - split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_flappy_entail_wit_4_4 : flappy_entail_wit_4_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (HPnew: FlappyPrefixOpt xs ys ls hs lc m (i+1) retval).
  { eapply flappy_prefix_step__trajectory_transition; eauto; lia. }
  pose proof (flappy_pipes_step__trajectory_transition hs m i PreH15) as HPipes.
  assert (HBool: (Z.leb (Znth i hs 0) m)=false) by (apply Z.leb_gt; lia).
  rewrite HBool in HPipes.
  replace (1-last) with 0 by lia.
  Left.
  Exists lc b h (i+1) 0 passed retval.
  split_pure_spatial.
  - cancel (IntArray.full work_a (m+1) lc);
    cancel (IntArray.full work_b (m+1) b);
    cancel (IntArray.full high n hs);
    cancel (IntArray.full low n ls);
    cancel (IntArray.full down n ys);
    cancel (IntArray.full up n xs);
    cancel (( &( "up" )) # Ptr |-> up);
    cancel (( &( "down" )) # Ptr |-> down);
    cancel (( &( "low" )) # Ptr |-> low);
    cancel (( &( "high" )) # Ptr |-> high);
    cancel (( &( "n" )) # Int |-> n);
    cancel (( &( "m" )) # Int |-> m);
    cancel (( &( "work_a" )) # Ptr |-> work_a);
    cancel (( &( "work_b" )) # Ptr |-> work_b);
    cancel (( &( "out_success" )) # Ptr |-> out_success);
    cancel (( &( "out_value" )) # Ptr |-> out_value);
    cancel (( &( "h" )) # Int |-> h);
    cancel (( &( "i" )) # Int |-> (i+1));
    cancel (( &( "last" )) # Int |-> 0);
    cancel (( &( "passed" )) # Int |-> passed);
    cancel (( &( "minimum" )) # Int |-> retval);
    cancel (out_success # Int |->_);
    cancel (out_value # Int |->_).
  - split_pures; dump_pre_spatial; (assumption || lia).
Qed.

Lemma proof_of_flappy_return_wit_1_split_goal_1 : flappy_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  eapply flappy_failure_result__trajectory_transition; eauto; lia.
Qed.

Lemma proof_of_flappy_return_wit_1 : flappy_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_flappy_return_wit_2_split_goal_1 : flappy_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst retval.
  eapply flappy_failure_result__trajectory_transition; eauto; lia.
Qed.

Lemma proof_of_flappy_return_wit_2 : flappy_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_return_wit_2_split_goal_1.
Qed.

Lemma proof_of_flappy_return_wit_3_split_goal_1 : flappy_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  eapply flappy_success_result__success_and_calls; eauto.
Qed.

Lemma proof_of_flappy_return_wit_3 : flappy_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_return_wit_3_split_goal_1.
Qed.

Lemma proof_of_flappy_return_wit_4_split_goal_1 : flappy_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = n) by lia. subst i.
  eapply flappy_success_result__success_and_calls; eauto.
Qed.

Lemma proof_of_flappy_return_wit_4 : flappy_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_return_wit_4_split_goal_1.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_1 : flappy_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_2 : flappy_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_3 : flappy_partial_solve_wit_11_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_4 : flappy_partial_solve_wit_11_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_5 : flappy_partial_solve_wit_11_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_6 : flappy_partial_solve_wit_11_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_7 : flappy_partial_solve_wit_11_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure_split_goal_8 : flappy_partial_solve_wit_11_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_11_pure : flappy_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_2.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_3.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_4.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_5.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_6.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_7.
  - Goal_apply proof_of_flappy_partial_solve_wit_11_pure_split_goal_8.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_1 : flappy_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_2 : flappy_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_3 : flappy_partial_solve_wit_12_pure_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_4 : flappy_partial_solve_wit_12_pure_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_5 : flappy_partial_solve_wit_12_pure_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_6 : flappy_partial_solve_wit_12_pure_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_7 : flappy_partial_solve_wit_12_pure_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure_split_goal_8 : flappy_partial_solve_wit_12_pure_split_goal_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold FlappyPre in PreH29.
  destruct PreH29 as (_ & _ & _ & _ & _ & _ & Hinput & _).
  specialize (Hinput i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_flappy_partial_solve_wit_12_pure : flappy_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_2.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_3.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_4.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_5.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_6.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_7.
  - Goal_apply proof_of_flappy_partial_solve_wit_12_pure_split_goal_8.
Qed.
