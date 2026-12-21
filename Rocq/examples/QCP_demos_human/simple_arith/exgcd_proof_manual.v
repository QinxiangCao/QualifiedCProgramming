From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import exgcd_c_program.
#[local] Existing Instance exgcd_c_program.ProgramCEnv | 0.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import exgcd_goal.
From SimpleC.EE.QCP_demos_human.simple_arith Require Import exgcd_proof_auto.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_exgcd_safety_wit_15_split_goal_1 : exgcd_safety_wit_15_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst x_v.
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  pose proof (Z.abs_nonneg a) as Han.
  assert (Hq : Z.abs (Z.quot a b) <= Z.abs a).
  { rewrite <- Z.quot_abs by exact PreH7.
    apply Z.quot_le_upper_bound; nia. }
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hqn.
  destruct (Z.abs_spec a); destruct (Z.abs_spec (Z.quot a b));
  destruct (Z.abs_spec y_v); nia.
Qed.

Lemma proof_of_exgcd_safety_wit_15_split_goal_2 : exgcd_safety_wit_15_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst x_v.
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  pose proof (Z.abs_nonneg a) as Han.
  assert (Hq : Z.abs (Z.quot a b) <= Z.abs a).
  { rewrite <- Z.quot_abs by exact PreH7.
    apply Z.quot_le_upper_bound; nia. }
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hqn.
  destruct (Z.abs_spec a); destruct (Z.abs_spec (Z.quot a b));
  destruct (Z.abs_spec y_v); nia.
Qed.

Lemma proof_of_exgcd_safety_wit_15 : exgcd_safety_wit_15.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_safety_wit_15_split_goal_1.
  - Goal_apply proof_of_exgcd_safety_wit_15_split_goal_2.
Qed.

Lemma proof_of_exgcd_safety_wit_16_split_goal_1 : exgcd_safety_wit_16_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst x_v.
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  pose proof (Z.abs_nonneg a) as Han.
  assert (Hq : Z.abs (Z.quot a b) <= Z.abs a).
  { rewrite <- Z.quot_abs by exact PreH7.
    apply Z.quot_le_upper_bound; nia. }
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hqn.
  destruct (Z.abs_spec a); destruct (Z.abs_spec (Z.quot a b));
  destruct (Z.abs_spec y_v); nia.
Qed.

Lemma proof_of_exgcd_safety_wit_16_split_goal_2 : exgcd_safety_wit_16_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  subst x_v.
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  pose proof (Z.abs_nonneg a) as Han.
  assert (Hq : Z.abs (Z.quot a b) <= Z.abs a).
  { rewrite <- Z.quot_abs by exact PreH7.
    apply Z.quot_le_upper_bound; nia. }
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hqn.
  destruct (Z.abs_spec a); destruct (Z.abs_spec (Z.quot a b));
  destruct (Z.abs_spec y_v); nia.
Qed.

Lemma proof_of_exgcd_safety_wit_16 : exgcd_safety_wit_16.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_safety_wit_16_split_goal_1.
  - Goal_apply proof_of_exgcd_safety_wit_16_split_goal_2.
Qed.

Lemma proof_of_exgcd_safety_wit_18_split_goal_1 : exgcd_safety_wit_18_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.gcd_nonneg b (Z.rem a b)) as Hd0.
  assert (Hd : 0 < Z.gcd b (Z.rem a b)).
  { destruct (Z.eq_dec (Z.gcd b (Z.rem a b)) 0) as [Hz|Hz]; [apply Z.gcd_eq_0_l in Hz|]; lia. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(pose proof (proj2 (Z.abs_pos b) PreH7); lia)) as Ha.
  rewrite Z.quot_abs, Z.rem_abs in Ha by exact PreH7.
  pose proof (Z.mul_quot_le (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hr.
  pose proof (Z.mul_quot_le (Z.abs b) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hb.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg x_v) as Hx.
  pose proof (Z.abs_nonneg y_v) as Hy.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hrem.
  assert (Hdx : Z.gcd b (Z.rem a b) * Z.abs x_v <= Z.abs (Z.rem a b)) by (clear - Hd PreH5 Hr; nia).
  assert (Hdy : Z.gcd b (Z.rem a b) * Z.abs y_v <= Z.abs b) by (clear - Hd PreH6 Hb; nia).
  assert (Hproduct : Z.gcd b (Z.rem a b) * Z.abs (Z.quot a b * y_v) <= Z.abs a).
  { rewrite Z.abs_mul. clear - Hdy Hq Hrem Ha; nia. }
  assert (Hsum : Z.gcd b (Z.rem a b) * Z.abs (x_v - Z.quot a b * y_v) <= Z.abs a).
  { pose proof (Z.abs_triangle x_v (- (Z.quot a b * y_v))) as Htri.
    rewrite Z.abs_opp, Z.abs_mul in Htri.
    change (Z.abs (x_v - Z.quot a b * y_v) <= Z.abs x_v + Z.abs (Z.quot a b) * Z.abs y_v) in Htri.
    clear - Hd Hdx Hdy Hq Ha Htri; nia. }
  assert (HaBound : Z.abs a <= INT_MAX).
  { apply Z.abs_le. lia. }
  pose proof (Z.abs_nonneg (x_v - Z.quot a b * y_v)) as Habs.
  assert (Hfinal : Z.abs (x_v - Z.quot a b * y_v) <= INT_MAX) by (clear - Hd Hsum Hproduct Habs HaBound; nia).
  apply Z.abs_le in Hfinal. lia.
Qed.

Lemma proof_of_exgcd_safety_wit_18_split_goal_2 : exgcd_safety_wit_18_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.gcd_nonneg b (Z.rem a b)) as Hd0.
  assert (Hd : 0 < Z.gcd b (Z.rem a b)).
  { destruct (Z.eq_dec (Z.gcd b (Z.rem a b)) 0) as [Hz|Hz]; [apply Z.gcd_eq_0_l in Hz|]; lia. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(pose proof (proj2 (Z.abs_pos b) PreH7); lia)) as Ha.
  rewrite Z.quot_abs, Z.rem_abs in Ha by exact PreH7.
  pose proof (Z.mul_quot_le (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hr.
  pose proof (Z.mul_quot_le (Z.abs b) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hb.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg x_v) as Hx.
  pose proof (Z.abs_nonneg y_v) as Hy.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hrem.
  assert (Hdx : Z.gcd b (Z.rem a b) * Z.abs x_v <= Z.abs (Z.rem a b)) by (clear - Hd PreH5 Hr; nia).
  assert (Hdy : Z.gcd b (Z.rem a b) * Z.abs y_v <= Z.abs b) by (clear - Hd PreH6 Hb; nia).
  assert (Hproduct : Z.gcd b (Z.rem a b) * Z.abs (Z.quot a b * y_v) <= Z.abs a).
  { rewrite Z.abs_mul. clear - Hdy Hq Hrem Ha; nia. }
  assert (Hsum : Z.gcd b (Z.rem a b) * Z.abs (x_v - Z.quot a b * y_v) <= Z.abs a).
  { pose proof (Z.abs_triangle x_v (- (Z.quot a b * y_v))) as Htri.
    rewrite Z.abs_opp, Z.abs_mul in Htri.
    change (Z.abs (x_v - Z.quot a b * y_v) <= Z.abs x_v + Z.abs (Z.quot a b) * Z.abs y_v) in Htri.
    clear - Hd Hdx Hdy Hq Ha Htri; nia. }
  assert (HaBound : Z.abs a <= INT_MAX).
  { apply Z.abs_le. lia. }
  pose proof (Z.abs_nonneg (x_v - Z.quot a b * y_v)) as Habs.
  assert (Hfinal : Z.abs (x_v - Z.quot a b * y_v) <= INT_MAX) by (clear - Hd Hsum Hproduct Habs HaBound; nia).
  apply Z.abs_le in Hfinal. lia.
Qed.

Lemma proof_of_exgcd_safety_wit_18 : exgcd_safety_wit_18.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_safety_wit_18_split_goal_1.
  - Goal_apply proof_of_exgcd_safety_wit_18_split_goal_2.
Qed.

Lemma proof_of_exgcd_safety_wit_19_split_goal_1 : exgcd_safety_wit_19_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.gcd_nonneg b (Z.rem a b)) as Hd0.
  assert (Hd : 0 < Z.gcd b (Z.rem a b)).
  { destruct (Z.eq_dec (Z.gcd b (Z.rem a b)) 0) as [Hz|Hz]; [apply Z.gcd_eq_0_l in Hz|]; lia. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(pose proof (proj2 (Z.abs_pos b) PreH7); lia)) as Ha.
  rewrite Z.quot_abs, Z.rem_abs in Ha by exact PreH7.
  pose proof (Z.mul_quot_le (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hr.
  pose proof (Z.mul_quot_le (Z.abs b) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hb.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg x_v) as Hx.
  pose proof (Z.abs_nonneg y_v) as Hy.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hrem.
  assert (Hdx : Z.gcd b (Z.rem a b) * Z.abs x_v <= Z.abs (Z.rem a b)) by (clear - Hd PreH5 Hr; nia).
  assert (Hdy : Z.gcd b (Z.rem a b) * Z.abs y_v <= Z.abs b) by (clear - Hd PreH6 Hb; nia).
  assert (Hproduct : Z.gcd b (Z.rem a b) * Z.abs (Z.quot a b * y_v) <= Z.abs a).
  { rewrite Z.abs_mul. clear - Hdy Hq Hrem Ha; nia. }
  assert (Hsum : Z.gcd b (Z.rem a b) * Z.abs (x_v - Z.quot a b * y_v) <= Z.abs a).
  { pose proof (Z.abs_triangle x_v (- (Z.quot a b * y_v))) as Htri.
    rewrite Z.abs_opp, Z.abs_mul in Htri.
    change (Z.abs (x_v - Z.quot a b * y_v) <= Z.abs x_v + Z.abs (Z.quot a b) * Z.abs y_v) in Htri.
    clear - Hd Hdx Hdy Hq Ha Htri; nia. }
  assert (HaBound : Z.abs a <= INT_MAX).
  { apply Z.abs_le. lia. }
  pose proof (Z.abs_nonneg (Z.quot a b * y_v)) as Habs.
  assert (Hfinal : Z.abs (Z.quot a b * y_v) <= INT_MAX) by (clear - Hd Hsum Hproduct Habs HaBound; nia).
  apply Z.abs_le in Hfinal. lia.
Qed.

Lemma proof_of_exgcd_safety_wit_19_split_goal_2 : exgcd_safety_wit_19_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.gcd_nonneg b (Z.rem a b)) as Hd0.
  assert (Hd : 0 < Z.gcd b (Z.rem a b)).
  { destruct (Z.eq_dec (Z.gcd b (Z.rem a b)) 0) as [Hz|Hz]; [apply Z.gcd_eq_0_l in Hz|]; lia. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(pose proof (proj2 (Z.abs_pos b) PreH7); lia)) as Ha.
  rewrite Z.quot_abs, Z.rem_abs in Ha by exact PreH7.
  pose proof (Z.mul_quot_le (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hr.
  pose proof (Z.mul_quot_le (Z.abs b) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hb.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg x_v) as Hx.
  pose proof (Z.abs_nonneg y_v) as Hy.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hrem.
  assert (Hdx : Z.gcd b (Z.rem a b) * Z.abs x_v <= Z.abs (Z.rem a b)) by (clear - Hd PreH5 Hr; nia).
  assert (Hdy : Z.gcd b (Z.rem a b) * Z.abs y_v <= Z.abs b) by (clear - Hd PreH6 Hb; nia).
  assert (Hproduct : Z.gcd b (Z.rem a b) * Z.abs (Z.quot a b * y_v) <= Z.abs a).
  { rewrite Z.abs_mul. clear - Hdy Hq Hrem Ha; nia. }
  assert (Hsum : Z.gcd b (Z.rem a b) * Z.abs (x_v - Z.quot a b * y_v) <= Z.abs a).
  { pose proof (Z.abs_triangle x_v (- (Z.quot a b * y_v))) as Htri.
    rewrite Z.abs_opp, Z.abs_mul in Htri.
    change (Z.abs (x_v - Z.quot a b * y_v) <= Z.abs x_v + Z.abs (Z.quot a b) * Z.abs y_v) in Htri.
    clear - Hd Hdx Hdy Hq Ha Htri; nia. }
  assert (HaBound : Z.abs a <= INT_MAX).
  { apply Z.abs_le. lia. }
  pose proof (Z.abs_nonneg (Z.quot a b * y_v)) as Habs.
  assert (Hfinal : Z.abs (Z.quot a b * y_v) <= INT_MAX) by (clear - Hd Hsum Hproduct Habs HaBound; nia).
  apply Z.abs_le in Hfinal. lia.
Qed.

Lemma proof_of_exgcd_safety_wit_19 : exgcd_safety_wit_19.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_safety_wit_19_split_goal_1.
  - Goal_apply proof_of_exgcd_safety_wit_19_split_goal_2.
Qed.

Lemma proof_of_exgcd_return_wit_1_split_goal_1 : exgcd_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  replace (x_v - (a ÷ b) * 0) with x_v by ring.
  assumption.
Qed.

Lemma proof_of_exgcd_return_wit_1_split_goal_2 : exgcd_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd b (Z.rem a b) = Z.gcd a b).
  { rewrite Z.gcd_comm, Z.gcd_rem by assumption. apply Z.gcd_comm. }
  rewrite <- Hg.
  nia.
Qed.

Lemma proof_of_exgcd_return_wit_1_split_goal_3 : exgcd_return_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd b (Z.rem a b) = Z.gcd a b).
  { rewrite Z.gcd_comm, Z.gcd_rem by assumption. apply Z.gcd_comm. }
  congruence.
Qed.

Lemma proof_of_exgcd_return_wit_1 : exgcd_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_1_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_1_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_1_split_goal_3.
Qed.

Lemma proof_of_exgcd_return_wit_2_split_goal_1 : exgcd_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.gcd_nonneg a b) as Hgn.
  assert (Hgp : 0 < Z.gcd a b).
  { assert (Z.gcd a b <> 0) by (intro H; apply Z.gcd_eq_0_r in H; contradiction).
    lia. }
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  assert (Hgb : Z.gcd a b <= Z.abs b).
  { apply Z.divide_pos_le; [exact Hb|].
    apply Z.divide_abs_r, Z.gcd_divide_r. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(lia)) as Hqr.
  rewrite Z.quot_abs, Z.rem_abs in Hqr by exact PreH7.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hr.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg y_v) as Hy.
  replace (0 - Z.quot a b * y_v) with (- (Z.quot a b * y_v)) by ring.
  rewrite Z.abs_opp, Z.abs_mul.
  apply Z.quot_le_lower_bound; [exact Hgp|].
  eapply Z.le_trans with (Z.gcd a b * Z.abs (Z.quot a b)).
  - apply Z.mul_le_mono_nonneg_l; [lia|nia].
  - nia.
Qed.

Lemma proof_of_exgcd_return_wit_2_split_goal_2 : exgcd_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (Z.gcd_nonneg a b) as Hgn.
  assert (Hgp : 0 < Z.gcd a b).
  { assert (Z.gcd a b <> 0) by (intro H; apply Z.gcd_eq_0_r in H; contradiction).
    lia. }
  pose proof (proj2 (Z.abs_pos b) PreH7) as Hb.
  assert (Hgb : Z.gcd a b <= Z.abs b).
  { apply Z.divide_pos_le; [exact Hb|].
    apply Z.divide_abs_r, Z.gcd_divide_r. }
  eapply Z.le_trans; [exact PreH6|].
  apply Z.quot_le_lower_bound; nia.
Qed.

Lemma proof_of_exgcd_return_wit_2_split_goal_3 : exgcd_return_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hg : Z.gcd b (Z.rem a b) = Z.gcd a b).
  { rewrite Z.gcd_comm, Z.gcd_rem by exact PreH7.
    apply Z.gcd_comm. }
  pose proof (Z.quot_rem a b PreH7) as Hqr.
  subst x_v. rewrite Hg in PreH2. nia.
Qed.

Lemma proof_of_exgcd_return_wit_2_split_goal_4 : exgcd_return_wit_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hg : Z.gcd b (Z.rem a b) = Z.gcd a b).
  { rewrite Z.gcd_comm, Z.gcd_rem by exact PreH7.
    apply Z.gcd_comm. }
  rewrite Hg in PreH1. exact PreH1.
Qed.

Lemma proof_of_exgcd_return_wit_2 : exgcd_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_2_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_2_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_2_split_goal_3.
  - Goal_apply proof_of_exgcd_return_wit_2_split_goal_4.
Qed.

Lemma proof_of_exgcd_return_wit_3_split_goal_1 : exgcd_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd a b = Z.gcd b (Z.rem a b)).
  { rewrite (Z.gcd_comm a b), <- (Z.gcd_rem a b PreH7).
    apply Z.gcd_comm. }
  pose proof (Z.gcd_nonneg b (Z.rem a b)) as Hd0.
  assert (Hd : 0 < Z.gcd b (Z.rem a b)).
  { destruct (Z.eq_dec (Z.gcd b (Z.rem a b)) 0) as [Hz|Hz]; [apply Z.gcd_eq_0_l in Hz|]; lia. }
  pose proof (Z.quot_rem (Z.abs a) (Z.abs b) ltac:(pose proof (proj2 (Z.abs_pos b) PreH7); lia)) as Ha.
  rewrite Z.quot_abs, Z.rem_abs in Ha by exact PreH7.
  pose proof (Z.mul_quot_le (Z.abs (Z.rem a b)) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hr.
  pose proof (Z.mul_quot_le (Z.abs b) (Z.gcd b (Z.rem a b)) (Z.abs_nonneg _) ltac:(lia)) as Hb.
  pose proof (Z.abs_nonneg (Z.quot a b)) as Hq.
  pose proof (Z.abs_nonneg x_v) as Hx.
  pose proof (Z.abs_nonneg y_v) as Hy.
  pose proof (Z.abs_nonneg (Z.rem a b)) as Hrem.
  assert (Hdx : Z.gcd b (Z.rem a b) * Z.abs x_v <= Z.abs (Z.rem a b)) by (clear - Hd PreH5 Hr; nia).
  assert (Hdy : Z.gcd b (Z.rem a b) * Z.abs y_v <= Z.abs b) by (clear - Hd PreH6 Hb; nia).
  assert (Hproduct : Z.gcd b (Z.rem a b) * Z.abs (Z.quot a b * y_v) <= Z.abs a).
  { rewrite Z.abs_mul. clear - Hdy Hq Hrem Ha; nia. }
  assert (Hsum : Z.gcd b (Z.rem a b) * Z.abs (x_v - Z.quot a b * y_v) <= Z.abs a).
  { pose proof (Z.abs_triangle x_v (- (Z.quot a b * y_v))) as Htri.
    rewrite Z.abs_opp, Z.abs_mul in Htri.
    change (Z.abs (x_v - Z.quot a b * y_v) <= Z.abs x_v + Z.abs (Z.quot a b) * Z.abs y_v) in Htri.
    clear - Hd Hdx Hdy Hq Ha Htri; nia. }
  rewrite Hg. apply Z.quot_le_lower_bound; assumption.
Qed.

Lemma proof_of_exgcd_return_wit_3_split_goal_2 : exgcd_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd a b = Z.gcd b (Z.rem a b)).
  { rewrite (Z.gcd_comm a b), <- (Z.gcd_rem a b PreH7).
    apply Z.gcd_comm. }
  rewrite Hg. exact PreH6.
Qed.

Lemma proof_of_exgcd_return_wit_3_split_goal_3 : exgcd_return_wit_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd a b = Z.gcd b (Z.rem a b)).
  { rewrite (Z.gcd_comm a b), <- (Z.gcd_rem a b PreH7).
    apply Z.gcd_comm. }
  rewrite Hg. pose proof (Z.quot_rem a b PreH7) as Hquot. clear - PreH2 Hquot; nia.
Qed.

Lemma proof_of_exgcd_return_wit_3_split_goal_4 : exgcd_return_wit_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(idtac).
  assert (Hg : Z.gcd a b = Z.gcd b (Z.rem a b)).
  { rewrite (Z.gcd_comm a b), <- (Z.gcd_rem a b PreH7).
    apply Z.gcd_comm. }
  rewrite Hg. exact PreH1.
Qed.

Lemma proof_of_exgcd_return_wit_3 : exgcd_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_3_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_3_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_3_split_goal_3.
  - Goal_apply proof_of_exgcd_return_wit_3_split_goal_4.
Qed.

Lemma proof_of_exgcd_return_wit_4_split_goal_1 : exgcd_return_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia); cbn; lia.
Qed.

Lemma proof_of_exgcd_return_wit_4_split_goal_2 : exgcd_return_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.gcd_0_r, Z.abs_neq by lia. ring.
Qed.

Lemma proof_of_exgcd_return_wit_4_split_goal_3 : exgcd_return_wit_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.gcd_0_r. assumption.
Qed.

Lemma proof_of_exgcd_return_wit_4 : exgcd_return_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_4_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_4_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_4_split_goal_3.
Qed.

Lemma proof_of_exgcd_return_wit_5_split_goal_1 : exgcd_return_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia); cbn; lia.
Qed.

Lemma proof_of_exgcd_return_wit_5_split_goal_2 : exgcd_return_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia); subst; reflexivity.
Qed.

Lemma proof_of_exgcd_return_wit_5_split_goal_3 : exgcd_return_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  subst. reflexivity.
Qed.

Lemma proof_of_exgcd_return_wit_5 : exgcd_return_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_5_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_5_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_5_split_goal_3.
Qed.

Lemma proof_of_exgcd_return_wit_6_split_goal_1 : exgcd_return_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia); cbn; lia.
Qed.

Lemma proof_of_exgcd_return_wit_6_split_goal_2 : exgcd_return_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.gcd_0_r, Z.abs_eq by lia. ring.
Qed.

Lemma proof_of_exgcd_return_wit_6_split_goal_3 : exgcd_return_wit_6_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia).
  rewrite Z.gcd_0_r. assumption.
Qed.

Lemma proof_of_exgcd_return_wit_6 : exgcd_return_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_return_wit_6_split_goal_1.
  - Goal_apply proof_of_exgcd_return_wit_6_split_goal_2.
  - Goal_apply proof_of_exgcd_return_wit_6_split_goal_3.
Qed.

Lemma proof_of_exgcd_partial_solve_wit_4_pure_split_goal_1 : exgcd_partial_solve_wit_4_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.rem_bound_abs a b PreH3) as Hrem.



  destruct (Z.abs_spec b); destruct (Z.abs_spec (Z.rem a b)); lia.
Qed.

Lemma proof_of_exgcd_partial_solve_wit_4_pure_split_goal_2 : exgcd_partial_solve_wit_4_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(idtac).
  dump_pre_spatial.
  pose proof (Z.rem_bound_abs a b PreH3) as Hrem.


  destruct (Z.abs_spec b); destruct (Z.abs_spec (Z.rem a b)); lia.
Qed.

Lemma proof_of_exgcd_partial_solve_wit_4_pure : exgcd_partial_solve_wit_4_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_exgcd_partial_solve_wit_4_pure_split_goal_1.
  - Goal_apply proof_of_exgcd_partial_solve_wit_4_pure_split_goal_2.
Qed.

Lemma proof_of_exgcd_Proof_entail_Inter : exgcd_Proof_entail_Inter.
Proof.
  LLM_pre_process ltac:(lia).
  cancel.
  do 4 (apply _derivable1_andp_intros; [dump_pre_spatial; assumption | ]).
  cancel.
  Intros_r retval.
  apply derivable1_wand_sepcon_adjoint.
  normalize.
  Split.
  - Intros u v. Exists u v.
    split_pure_spatial; [cancel | split_pures; dump_pre_spatial; assumption].
  - Split.
    + Intros u v. Exists u v.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; assumption].
    + Intros u v. Exists u v.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; assumption].
Qed.

