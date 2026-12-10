From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Import P2822_goal.
From SimpleC.EE.LLM_bench.NOIP.y2016.P2822 Require Import P2822_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2016.P2822.P2822_lib.
Local Open Scope sac.

Lemma proof_of_P2822_prepare_safety_wit_12_split_goal_1 : P2822_prepare_safety_wit_12_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hleft : 0 <= Znth ((i-1)*(limit+1)+(j-1)) coeff 0 < k).
  { eapply pascal_coeff_range__initialization_and_coeff_safety; eauto; nia. }
  assert (Hright : 0 <= Znth ((i-1)*(limit+1)+j) coeff 0 < k).
  { eapply pascal_coeff_range__initialization_and_coeff_safety; eauto; nia. }
  dump_pre_spatial. subst width.
  replace ((i-1)*(limit+1)+j-1) with ((i-1)*(limit+1)+(j-1)) by ring.
  lia || int_auto.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_12_split_goal_2 : P2822_prepare_safety_wit_12_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hleft : 0 <= Znth ((i-1)*(limit+1)+(j-1)) coeff 0 < k).
  { eapply pascal_coeff_range__initialization_and_coeff_safety; eauto; nia. }
  assert (Hright : 0 <= Znth ((i-1)*(limit+1)+j) coeff 0 < k).
  { eapply pascal_coeff_range__initialization_and_coeff_safety; eauto; nia. }
  dump_pre_spatial. subst width.
  replace ((i-1)*(limit+1)+j-1) with ((i-1)*(limit+1)+(j-1)) by ring.
  lia || int_auto.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_12 : P2822_prepare_safety_wit_12.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_12_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_12_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_43_split_goal_1 : P2822_prepare_safety_wit_43_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_43_split_goal_2 : P2822_prepare_safety_wit_43_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_43 : P2822_prepare_safety_wit_43.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_43_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_43_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_48_split_goal_1 : P2822_prepare_safety_wit_48_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_48_split_goal_2 : P2822_prepare_safety_wit_48_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_48 : P2822_prepare_safety_wit_48.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_48_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_48_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_53_split_goal_1 : P2822_prepare_safety_wit_53_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_53_split_goal_2 : P2822_prepare_safety_wit_53_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_53 : P2822_prepare_safety_wit_53.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_53_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_53_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_58_split_goal_1 : P2822_prepare_safety_wit_58_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_58_split_goal_2 : P2822_prepare_safety_wit_58_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_58 : P2822_prepare_safety_wit_58.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_58_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_58_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_63_split_goal_1 : P2822_prepare_safety_wit_63_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_63_split_goal_2 : P2822_prepare_safety_wit_63_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts (i - 1) j Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with ((i - 1) * (limit + 1) + j) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_63 : P2822_prepare_safety_wit_63.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_63_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_63_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_82_split_goal_1 : P2822_prepare_safety_wit_82_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_82_split_goal_2 : P2822_prepare_safety_wit_82_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 1
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_82 : P2822_prepare_safety_wit_82.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_82_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_82_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_87_split_goal_1 : P2822_prepare_safety_wit_87_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_87_split_goal_2 : P2822_prepare_safety_wit_87_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_87 : P2822_prepare_safety_wit_87.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_87_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_87_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_92_split_goal_1 : P2822_prepare_safety_wit_92_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_92_split_goal_2 : P2822_prepare_safety_wit_92_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_92 : P2822_prepare_safety_wit_92.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_92_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_92_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_97_split_goal_1 : P2822_prepare_safety_wit_97_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_97_split_goal_2 : P2822_prepare_safety_wit_97_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia).
  dump_pre_spatial.
  pose proof (prefix_neighbor_sum_bounds__prefix_safety_add
    limit k coeff counts i j width 0
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(assumption) ltac:(lia)).
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_97 : P2822_prepare_safety_wit_97.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_97_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_97_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_102_split_goal_1 : P2822_prepare_safety_wit_102_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts i (j - 1) Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with (i * (limit + 1) + (j - 1)) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_102_split_goal_2 : P2822_prepare_safety_wit_102_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k ?upto ?coeff ?counts |- context[Znth ?index ?counts 0] =>
    pose proof (pascal_prefix_cell_bounds__prefix_safety_first
      limit k upto coeff counts i (j - 1) Htable
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia)) as Hcount;
    replace index with (i * (limit + 1) + (j - 1)) by nia
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_102 : P2822_prepare_safety_wit_102.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_102_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_102_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_131_split_goal_1 : P2822_prepare_safety_wit_131_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 1
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_131_split_goal_2 : P2822_prepare_safety_wit_131_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 1
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_131 : P2822_prepare_safety_wit_131.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_131_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_131_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_138_split_goal_1 : P2822_prepare_safety_wit_138_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_138_split_goal_2 : P2822_prepare_safety_wit_138_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_138 : P2822_prepare_safety_wit_138.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_138_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_138_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_145_split_goal_1 : P2822_prepare_safety_wit_145_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_145_split_goal_2 : P2822_prepare_safety_wit_145_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_145 : P2822_prepare_safety_wit_145.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_145_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_145_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_safety_wit_152_split_goal_1 : P2822_prepare_safety_wit_152_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_152_split_goal_2 : P2822_prepare_safety_wit_152_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with
  | Htable : PascalPrefixTable ?limit ?k (?i * ?width + ?j) ?coeff ?counts |- _ =>
      pose proof (prefix_subtraction_bounds__prefix_safety_subtract
        limit k coeff counts i j width 0
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Htable)
  end.
  lia.
Qed.

Lemma proof_of_P2822_prepare_safety_wit_152 : P2822_prepare_safety_wit_152.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_safety_wit_152_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_safety_wit_152_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_1 : P2822_prepare_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hseg : forall (n:nat) x lo,
    IntArray.seg_shape x lo (lo + Z.of_nat n) |--
    EX l : list Z, IntArray.seg x lo (lo + Z.of_nat n) l).
  { induction n as [|n IH]; intros x lo.
    - replace (lo + Z.of_nat 0) with lo by lia.
      rewrite IntArray.seg_shape_empty.
      Exists (@nil Z). rewrite IntArray.seg_empty.
      split_pure_spatial; [cancel | split_pures; dump_pre_spatial; lia].
    - rewrite (IntArray.seg_shape_unfold x lo (lo+Z.of_nat(S n))) by lia.
      Intros v.
      replace (lo + Z.of_nat(S n)) with ((lo+1)+Z.of_nat n) by lia.
      sep_apply (IH x (lo+1)). Intros l.
      Exists (v::l). rewrite IntArray.seg_unfold. cancel.
  }
  assert (Hfull : forall x n, 0<=n -> IntArray.full_shape x n |-- EX l:list Z, IntArray.full x n l).
  { intros x n Hn. sep_apply (IntArray.full_shape_to_seg_shape x n).
    replace n with (0 + Z.of_nat (Z.to_nat n)) by lia.
    sep_apply (Hseg (Z.to_nat n) x 0). Intros l.
    Exists l. unfold IntArray.full, IntArray.seg, store_array.
    replace (0 + Z.of_nat (Z.to_nat n)) with n by lia. cancel.
  }
  sep_apply (Hfull choose_mod ((limit+1)*(limit+1)) ltac:(nia)). Intros coeff.
  sep_apply (Hfull prefix ((limit+1)*(limit+1)) ltac:(nia)). Intros counts.
  Exists coeff counts. split_pure_spatial; [cancel | split_pures].
  all: dump_pre_spatial; try nia.
  replace (0 * (limit+1)) with 0 by ring.
  apply pascal_prefix_zero__initialization_and_coeff_safety; lia.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_2_split_goal_1 : P2822_prepare_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  subst width. simpl Z.add. try nia.
  replace (i * (limit + 1) + 0) with (i * (limit + 1)) by ring. exact PreH11.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_2_split_goal_2 : P2822_prepare_entail_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: subst width; nia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_2_split_goal_3 : P2822_prepare_entail_wit_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: subst width; nia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_2 : P2822_prepare_entail_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_entail_wit_2_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_entail_wit_2_split_goal_2.
  - Goal_apply proof_of_P2822_prepare_entail_wit_2_split_goal_3.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_1_split_goal_1 : P2822_prepare_entail_wit_3_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_1_split_goal_2 : P2822_prepare_entail_wit_3_1_split_goal_2.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_1_split_goal_3 : P2822_prepare_entail_wit_3_1_split_goal_3.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_1 : P2822_prepare_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray.full prefix ?n ?l] =>
      prop_apply_p (IntArray.full_Zlength prefix n l)
    end
  end.
  Intros_p Hcountslen.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray.full choose_mod ?n ?l] =>
      prop_apply_p (IntArray.full_Zlength choose_mod n l)
    end
  end.
  Intros_p Hcoefflen.
  rewrite Zlength_replace_Znth in Hcountslen, Hcoefflen.
  subst width.
  Exists (replace_Znth (i*(limit+1)+j)
    (Z.rem (Znth ((i-1)*(limit+1)+j-1) coeff 0 +
            Znth ((i-1)*(limit+1)+j) coeff 0) k) coeff).
  Exists (replace_Znth (i*(limit+1)+j)
    (1 + Znth ((i-1)*(limit+1)+j) counts 0 +
     Znth (i*(limit+1)+j-1) counts 0 -
     Znth ((i-1)*(limit+1)+j-1) counts 0) counts).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try nia.
    eapply interior_write__pascal_interior; try eassumption; try lia.

Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_2_split_goal_1 : P2822_prepare_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_2_split_goal_2 : P2822_prepare_entail_wit_3_2_split_goal_2.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_2_split_goal_3 : P2822_prepare_entail_wit_3_2_split_goal_3.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_2 : P2822_prepare_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength choose_mod (width*width) (replace_Znth (i*width+j) 0 coeff)).
  Intros_p Hcoefflen.
  prop_apply_p (IntArray.full_Zlength prefix (width*width) (replace_Znth (i*width+j) (0 + Znth ((i-1)*width+j) counts 0 + Znth (i*width+j-1) counts 0 - Znth ((i-1)*width+j-1) counts 0) counts)).
  Intros_p Hcountlen.
  rewrite replace_length__prefix_boundaries in Hcoefflen, Hcountlen.
  Exists (replace_Znth (i*width+j) 0 coeff) (replace_Znth (i*width+j) (0 + Znth ((i-1)*width+j) counts 0 + Znth (i*width+j-1) counts 0 - Znth ((i-1)*width+j-1) counts 0) counts).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try nia.
  subst width.
  eapply boundary_prefix_step__prefix_boundaries; eauto; try lia.
  destruct (Z.ltb_spec i j); lia.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_3_split_goal_1 : P2822_prepare_entail_wit_3_3_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_3_split_goal_2 : P2822_prepare_entail_wit_3_3_split_goal_2.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_3_split_goal_3 : P2822_prepare_entail_wit_3_3_split_goal_3.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_3 : P2822_prepare_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength choose_mod (width*width) (replace_Znth (i*width+j) 1 coeff)).
  Intros_p Hcoefflen.
  prop_apply_p (IntArray.full_Zlength prefix (width*width) (replace_Znth (i*width+j) (0 + Znth ((i-1)*width+j) counts 0 + Znth (i*width+j-1) counts 0 - Znth ((i-1)*width+j-1) counts 0) counts)).
  Intros_p Hcountlen.
  rewrite replace_length__prefix_boundaries in Hcoefflen, Hcountlen.
  Exists (replace_Znth (i*width+j) 1 coeff) (replace_Znth (i*width+j) (0 + Znth ((i-1)*width+j) counts 0 + Znth (i*width+j-1) counts 0 - Znth ((i-1)*width+j-1) counts 0) counts).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try nia.
  subst width.
  eapply boundary_prefix_step__prefix_boundaries; eauto; try lia.
  destruct (Z.ltb_spec i j); lia.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_4_split_goal_1 : P2822_prepare_entail_wit_3_4_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_4_split_goal_2 : P2822_prepare_entail_wit_3_4_split_goal_2.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_4_split_goal_3 : P2822_prepare_entail_wit_3_4_split_goal_3.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_4 : P2822_prepare_entail_wit_3_4.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  match goal with |- ?P |-- _ =>
    match P with context [IntArray.full prefix ?n ?l] =>
      prop_apply_p (IntArray.full_Zlength prefix n l)
    end
  end.
  Intros_p Hcountslen.
  match goal with |- ?P |-- _ =>
    match P with context [IntArray.full choose_mod ?n ?l] =>
      prop_apply_p (IntArray.full_Zlength choose_mod n l)
    end
  end.
  Intros_p Hcoefflen.
  rewrite Zlength_replace_Znth in Hcountslen, Hcoefflen.
  subst width.
  Exists (replace_Znth (i*(limit+1)+j)
    (Z.rem (Znth ((i-1)*(limit+1)+j-1) coeff 0 +
            Znth ((i-1)*(limit+1)+j) coeff 0) k) coeff).
  Exists (replace_Znth (i*(limit+1)+j)
    (0 + Znth ((i-1)*(limit+1)+j) counts 0 +
     Znth (i*(limit+1)+j-1) counts 0 -
     Znth ((i-1)*(limit+1)+j-1) counts 0) counts).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try nia.
    eapply interior_write__pascal_interior; try eassumption; try lia.

Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_5_split_goal_1 : P2822_prepare_entail_wit_3_5_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_5 : P2822_prepare_entail_wit_3_5.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength choose_mod (width*width) (replace_Znth (i*width+j) 1 coeff)).
  Intros_p Hcoefflen.
  prop_apply_p (IntArray.full_Zlength prefix (width*width) (replace_Znth (i*width+j) 0 counts)).
  Intros_p Hcountlen.
  rewrite replace_length__prefix_boundaries in Hcoefflen, Hcountlen.
  Exists (replace_Znth (i*width+j) 1 coeff) (replace_Znth (i*width+j) 0 counts).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try nia.
  subst width.
  assert (i=0 /\ j=0) by lia. destruct H as [-> ->]. cbn.
  apply origin_step__prefix_boundaries; auto; lia.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_6_split_goal_1 : P2822_prepare_entail_wit_3_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (i=0) by lia. subst i. subst width.
  cbn [Z.mul] in *.
  eapply first_row_zero_write__prefix_boundaries; eauto; lia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_3_6 : P2822_prepare_entail_wit_3_6.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_prepare_entail_wit_3_6_split_goal_1.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_3_7_split_goal_1 : P2822_prepare_entail_wit_3_7_split_goal_1.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_7_split_goal_2 : P2822_prepare_entail_wit_3_7_split_goal_2.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_7_split_goal_3 : P2822_prepare_entail_wit_3_7_split_goal_3.
Proof. Abort.

Lemma proof_of_P2822_prepare_entail_wit_3_7 : P2822_prepare_entail_wit_3_7.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength choose_mod (width*width) (replace_Znth (i*width+j) 1 coeff)).
  Intros_p Hcoefflen.
  prop_apply_p (IntArray.full_Zlength prefix (width*width) (replace_Znth (i*width+j) (0+Znth ((i-1)*width+j) counts 0) counts)).
  Intros_p Hcountlen.
  rewrite replace_length__prefix_boundaries in Hcoefflen, Hcountlen.
  Exists (replace_Znth (i*width+j) 1 coeff) (replace_Znth (i*width+j) (0+Znth ((i-1)*width+j) counts 0) counts).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try nia.
  subst width.
  assert (j=0) by lia. subst j. rewrite !Z.add_0_r in *.
  apply first_column_step__prefix_boundaries; auto; lia.
Qed. 

Lemma proof_of_P2822_prepare_entail_wit_4_split_goal_1 : P2822_prepare_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hj : j = width) by lia. subst j width.
  replace ((i + 1) * (limit + 1)) with (i * (limit + 1) + (limit + 1)) by ring. exact PreH17.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_4_split_goal_2 : P2822_prepare_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  all: subst width; nia.
Qed.

Lemma proof_of_P2822_prepare_entail_wit_4 : P2822_prepare_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P2822_prepare_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_P2822_prepare_entail_wit_4_split_goal_2.
Qed. 

Lemma proof_of_P2822_prepare_return_wit_1 : P2822_prepare_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (i = width) by lia.
  subst i.
  subst width.
  Exists coeff counts.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial. exact PreH11.
Qed.

Lemma proof_of_P2822_query_return_wit_1_split_goal_1 : P2822_query_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(apply PreH9; lia).
Qed.

Lemma proof_of_P2822_query_return_wit_1 : P2822_query_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_query_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_P2822_return_wit_1_split_goal_1 : P2822_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(
    destruct (PreH1 n m ltac:(lia) ltac:(lia) PreH11) as [_ Hcount];
    exact Hcount).
Qed.

Lemma proof_of_P2822_return_wit_1 : P2822_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P2822_return_wit_1_split_goal_1.
Qed.
