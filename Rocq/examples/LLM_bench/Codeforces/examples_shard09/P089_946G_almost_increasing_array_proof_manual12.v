From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard09 Require Import P089_946G_almost_increasing_array_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P089_946G_almost_increasing_array_lib.
Local Open Scope sac.



Lemma proof_of_solver_partial_solve_wit_53_pure_split_goal_1 : solver_partial_solve_wit_53_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_53_pure : solver_partial_solve_wit_53_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_53_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_54_pure_split_goal_1 : solver_partial_solve_wit_54_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_54_pure : solver_partial_solve_wit_54_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_54_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_55_pure_split_goal_1 : solver_partial_solve_wit_55_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_55_pure : solver_partial_solve_wit_55_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_55_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_56_pure_split_goal_1 : solver_partial_solve_wit_56_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH68 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_56_pure_split_goal_2 : solver_partial_solve_wit_56_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH61 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_56_pure : solver_partial_solve_wit_56_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_56_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_56_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_57_pure_split_goal_1 : solver_partial_solve_wit_57_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_57_pure : solver_partial_solve_wit_57_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_57_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_58_pure_split_goal_1 : solver_partial_solve_wit_58_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH68 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_58_pure_split_goal_2 : solver_partial_solve_wit_58_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH61 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_58_pure : solver_partial_solve_wit_58_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_58_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_58_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_59_pure_split_goal_1 : solver_partial_solve_wit_59_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_59_pure : solver_partial_solve_wit_59_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_59_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_60_pure_split_goal_1 : solver_partial_solve_wit_60_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH68 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_60_pure_split_goal_2 : solver_partial_solve_wit_60_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH61 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_60_pure : solver_partial_solve_wit_60_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_60_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_60_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_61_pure_split_goal_1 : solver_partial_solve_wit_61_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_61_pure : solver_partial_solve_wit_61_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_61_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_62_pure_split_goal_1 : solver_partial_solve_wit_62_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH68 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_62_pure_split_goal_2 : solver_partial_solve_wit_62_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH61 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_62_pure : solver_partial_solve_wit_62_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_62_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_62_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_63_pure_split_goal_1 : solver_partial_solve_wit_63_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_63_pure : solver_partial_solve_wit_63_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_63_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_64_pure_split_goal_1 : solver_partial_solve_wit_64_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  assert (Hb : RangeMax m0 1 (retval + 1) <= n).
  { apply rangemax_le_bound__pure_d1_bound_bit0.
    - unfold MaxBitNeg. lia.
    - intros r Hr. specialize (PreH60 r ltac:(lia)). lia. }
  lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_64_pure_split_goal_2 : solver_partial_solve_wit_64_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH53 k ltac:(lia)). lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_64_pure : solver_partial_solve_wit_64_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_64_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_64_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_65_pure_split_goal_1 : solver_partial_solve_wit_65_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_65_pure : solver_partial_solve_wit_65_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_65_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_66_pure_split_goal_1 : solver_partial_solve_wit_66_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  destruct Hk as [Hk1 Hk2].
  match goal with
  | H : forall _ : Z, ((0 <= _) /\ (_ < ?b)) -> _ |- _ =>
      assert (Hb : (0 <= k) /\ (k < b)) by lia;
      specialize (H k Hb); tauto
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_66_pure : solver_partial_solve_wit_66_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_66_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_67_pure_split_goal_1 : solver_partial_solve_wit_67_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    intros k Hk;
    pose proof (PreH63 k ltac:(lia)) as Hpack;
    lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_67_pure : solver_partial_solve_wit_67_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_67_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_68_pure_split_goal_1 : solver_partial_solve_wit_68_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    intros k Hk;
    pose proof (PreH63 k ltac:(lia)) as Hpack;
    lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_68_pure : solver_partial_solve_wit_68_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_68_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_69_pure_split_goal_1 : solver_partial_solve_wit_69_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    intros k Hk;
    pose proof (PreH63 k ltac:(lia)) as Hpack;
    lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_69_pure : solver_partial_solve_wit_69_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_69_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_70_pure_split_goal_1 : solver_partial_solve_wit_70_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    intros k Hk;
    pose proof (PreH63 k ltac:(lia)) as Hpack;
    lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_70_pure : solver_partial_solve_wit_70_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_70_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_71_pure_split_goal_1 : solver_partial_solve_wit_71_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    intros k Hk;
    pose proof (PreH63 k ltac:(lia)) as Hpack;
    lia).
Qed.

Lemma proof_of_solver_partial_solve_wit_71_pure : solver_partial_solve_wit_71_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_71_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_72_pure_split_goal_1 : solver_partial_solve_wit_72_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH63 k ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_72_pure : solver_partial_solve_wit_72_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_72_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_73_pure_split_goal_1 : solver_partial_solve_wit_73_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH61 k ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_73_pure : solver_partial_solve_wit_73_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_73_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_74_pure_split_goal_1 : solver_partial_solve_wit_74_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH55 k ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_74_pure : solver_partial_solve_wit_74_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_74_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_75_pure_split_goal_1 : solver_partial_solve_wit_75_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  intros k Hk.
  specialize (PreH55 k ltac:(lia)).
  tauto.
Qed.

Lemma proof_of_solver_partial_solve_wit_75_pure : solver_partial_solve_wit_75_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_75_pure_split_goal_1.
Qed.

Lemma proof_of_solver_partial_solve_wit_76_pure_split_goal_1 : solver_partial_solve_wit_76_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | Heq : ?v = RangeMax ?mm 1 (?idx + 1) |- ?v + 1 <= _ =>
      assert (Hb : RangeMax mm 1 (idx + 1) <= n) by
        (apply rangemax_le_bound__pure_d1_bound_bit1;
         [ unfold MaxBitNeg; lia
         | intros r Hrr;
           match goal with
           | Hm : forall q : Z, (0 <= q /\ q <= nvals) -> _ |- _ =>
               pose proof (Hm r ltac:(lia)) as Hbound; intuition lia
           end ]);
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_76_pure_split_goal_2 : solver_partial_solve_wit_76_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  intros k Hk.
  match goal with
  | Hp : forall q : Z, (0 <= q /\ q < nvals + 1) ->
           ((((_ /\ _) /\ _) /\ _) /\ _) /\ _ |- _ =>
      specialize (Hp k ltac:(lia));
      exact (conj (proj2 (proj1 (proj1 (proj1 Hp)))) (proj2 (proj1 (proj1 Hp))))
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_76_pure : solver_partial_solve_wit_76_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_76_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_76_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_77_pure_split_goal_1 : solver_partial_solve_wit_77_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | Heq : ?v = RangeMax ?mm 1 (?idx + 1) |- ?v + 1 <= _ =>
      assert (Hb : RangeMax mm 1 (idx + 1) <= n) by
        (apply rangemax_le_bound__pure_d1_bound_bit1;
         [ unfold MaxBitNeg; lia
         | intros r Hrr;
           match goal with
           | Hm : forall q : Z, (0 <= q /\ q <= nvals) -> _ |- _ =>
               pose proof (Hm r ltac:(lia)) as Hbound; intuition lia
           end ]);
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_77_pure_split_goal_2 : solver_partial_solve_wit_77_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  intros k Hk.
  match goal with
  | Hp : forall q : Z, (0 <= q /\ q < nvals + 1) ->
           ((((_ /\ _) /\ _) /\ _) /\ _) /\ _ |- _ =>
      specialize (Hp k ltac:(lia));
      exact (conj (proj2 (proj1 (proj1 (proj1 Hp)))) (proj2 (proj1 (proj1 Hp))))
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_77_pure : solver_partial_solve_wit_77_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_77_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_77_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_78_pure_split_goal_1 : solver_partial_solve_wit_78_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | Heq : ?v = RangeMax ?mm 1 (?idx + 1) |- ?v + 1 <= _ =>
      assert (Hb : RangeMax mm 1 (idx + 1) <= n) by
        (apply rangemax_le_bound__pure_d1_bound_bit1;
         [ unfold MaxBitNeg; lia
         | intros r Hrr;
           match goal with
           | Hm : forall q : Z, (0 <= q /\ q <= nvals) -> _ |- _ =>
               pose proof (Hm r ltac:(lia)) as Hbound; intuition lia
           end ]);
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_78_pure_split_goal_2 : solver_partial_solve_wit_78_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  intros k Hk.
  match goal with
  | Hp : forall q : Z, (0 <= q /\ q < nvals + 1) ->
           ((((_ /\ _) /\ _) /\ _) /\ _) /\ _ |- _ =>
      specialize (Hp k ltac:(lia));
      exact (conj (proj2 (proj1 (proj1 (proj1 Hp)))) (proj2 (proj1 (proj1 Hp))))
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_78_pure : solver_partial_solve_wit_78_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_78_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_78_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_79_pure_split_goal_1 : solver_partial_solve_wit_79_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | Heq : ?v = RangeMax ?mm 1 (?idx + 1) |- ?v + 1 <= _ =>
      assert (Hb : RangeMax mm 1 (idx + 1) <= n) by
        (apply rangemax_le_bound__pure_d1_bound_bit1;
         [ unfold MaxBitNeg; lia
         | intros r Hrr;
           match goal with
           | Hm : forall q : Z, (0 <= q /\ q <= nvals) -> _ |- _ =>
               pose proof (Hm r ltac:(lia)) as Hbound; intuition lia
           end ]);
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_79_pure_split_goal_2 : solver_partial_solve_wit_79_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  intros k Hk.
  match goal with
  | Hp : forall q : Z, (0 <= q /\ q < nvals + 1) ->
           ((((_ /\ _) /\ _) /\ _) /\ _) /\ _ |- _ =>
      specialize (Hp k ltac:(lia));
      exact (conj (proj2 (proj1 (proj1 (proj1 Hp)))) (proj2 (proj1 (proj1 Hp))))
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_79_pure : solver_partial_solve_wit_79_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_79_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_79_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_80_pure_split_goal_1 : solver_partial_solve_wit_80_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  match goal with
  | Heq : ?v = RangeMax ?mm 1 (?idx + 1) |- ?v + 1 <= _ =>
      assert (Hb : RangeMax mm 1 (idx + 1) <= n) by
        (apply rangemax_le_bound__pure_d1_bound_bit1;
         [ unfold MaxBitNeg; lia
         | intros r Hrr;
           match goal with
           | Hm : forall q : Z, (0 <= q /\ q <= nvals) -> _ |- _ =>
               pose proof (Hm r ltac:(lia)) as Hbound; intuition lia
           end ]);
      rewrite Heq; lia
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_80_pure_split_goal_2 : solver_partial_solve_wit_80_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  intros k Hk.
  match goal with
  | Hp : forall q : Z, (0 <= q /\ q < nvals + 1) ->
           ((((_ /\ _) /\ _) /\ _) /\ _) /\ _ |- _ =>
      specialize (Hp k ltac:(lia));
      exact (conj (proj2 (proj1 (proj1 (proj1 Hp)))) (proj2 (proj1 (proj1 Hp))))
  end.
Qed.

Lemma proof_of_solver_partial_solve_wit_80_pure : solver_partial_solve_wit_80_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_80_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_80_pure_split_goal_2.
Qed.
