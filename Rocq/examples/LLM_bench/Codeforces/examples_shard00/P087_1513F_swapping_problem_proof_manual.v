From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_c_program.
#[local] Existing Instance P087_1513F_swapping_problem_c_program.ProgramCEnv | 0.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_goal.
From SimpleC.EE.LLM_bench.Codeforces.examples_shard00 Require Import P087_1513F_swapping_problem_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib.
Local Open Scope sac.

Lemma proof_of_overlap_safety_wit_26_split_goal_1 : overlap_safety_wit_26_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  pose proof (prefix_right_maxima_value_bounds__priority_overlap_safety_bounds
    sorted prefix nb (lo - 1) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia)) as Hprefix_bounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_26_split_goal_2 : overlap_safety_wit_26_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  pose proof (prefix_right_maxima_value_bounds__priority_overlap_safety_bounds
    sorted prefix nb (lo - 1) ltac:(assumption) ltac:(assumption)
    ltac:(assumption) ltac:(lia)) as Hprefix_bounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_26 : overlap_safety_wit_26.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_safety_wit_26_split_goal_1.
  - Goal_apply proof_of_overlap_safety_wit_26_split_goal_2.
Qed.

Lemma proof_of_overlap_safety_wit_27_split_goal_1 : overlap_safety_wit_27_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_27_split_goal_2 : overlap_safety_wit_27_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i inhabitant ltac:(assumption) ltac:(lia)) as Hbounds.
  lia.
Qed.

Lemma proof_of_overlap_safety_wit_27 : overlap_safety_wit_27.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_safety_wit_27_split_goal_1.
  - Goal_apply proof_of_overlap_safety_wit_27_split_goal_2.
Qed.

Lemma proof_of_overlap_entail_wit_1 : overlap_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted (@nil Z).
  unfold PrefixRightMaxima.
  simpl Zlength.
  split_pure_spatial.
  - rewrite (IntArray.full_empty retval 0).
    replace (retval + (0 * sizeof(INT))) with retval by lia.
    replace (nb - 0) with nb by lia.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. lia.
  - split_pures.
    all: dump_pre_spatial.
    all: (try lia; try assumption).
    + reflexivity.
    + split; [reflexivity | intros; lia].
Qed.

Lemma proof_of_overlap_entail_wit_2 : overlap_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (SegArray.full a na left).
    sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (IntArray.undef_full_split_to_undef_full
         (pref + i * sizeof(INT)) 1 (nb - i) ltac:(lia)).
    replace (pref + i * sizeof(INT) + 1 * sizeof(INT)) with
      (pref + (i + 1) * sizeof(INT)) by ring.
    rewrite (IntArray.undef_full_unfold
      (pref + i * sizeof(INT)) 0 (@nil Z)) by lia.
    rewrite (IntArray.undef_seg_empty (pref + i * sizeof(INT)) 1).
    unfold store_segment.
    replace (pref + i * sizeof(INT) + 0 * sizeof(INT)) with
      (pref + i * sizeof(INT)) by ring.
    asrt_simpl.
    cancel (IntArray.full pref i prefix).
    cancel (IntArray.undef_full
      (pref + (i + 1) * sizeof(INT)) (nb - i - 1)).
    cancel ((pref + i * sizeof(INT)) # Int |->_).
    cancel (SegArray.full b i (sublist 0 i sorted)).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant)).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant)).
    cancel (SegArray.full
      (b + (i + 1) * sizeof("Seg"))
      (nb - i - 1) (sublist (i + 1) nb sorted)).
    cancel (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant)).
    cancel (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_overlap_entail_wit_3_1 : overlap_entail_wit_3_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [Znth (i - 1) prefix 0]).
  split_pure_spatial.
  - change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant)).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (Znth (i - 1) prefix 0) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rewrite Hnth in *.
    rewrite <- (Z.max_l
      (Znth (i - 1) prefix 0) (snd (Znth i sorted (0, 0)))) by lia.
    apply prefix_right_maxima_snoc__overlap_prefix_construction; [lia | assumption].
Qed.

Lemma proof_of_overlap_entail_wit_3_2 : overlap_entail_wit_3_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [snd (Znth i sorted inhabitant)]).
  split_pure_spatial.
  - change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant)).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (snd (Znth i sorted inhabitant)) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    assert (Hprefix_nil : prefix = nil).
    { destruct prefix as [|value values].
      - reflexivity.
      - rewrite Zlength_cons in PreH10.
        pose proof (Zlength_nonneg values). lia. }
    rewrite Hprefix_nil, Hnth, PreH1. simpl.
    apply prefix_right_maxima_singleton__overlap_prefix_construction. lia.
Qed.

Lemma proof_of_overlap_entail_wit_3_3 : overlap_entail_wit_3_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hnth : Znth i sorted inhabitant = Znth i sorted (0, 0)).
  { apply Znth_indep. lia. }
  Exists sorted (prefix ++ [snd (Znth i sorted inhabitant)]).
  split_pure_spatial.
  - change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i sorted inhabitant)).
    change (&(((b + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant))
      with (&(((b + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i sorted inhabitant)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted i inhabitant ltac:(lia) ltac:(lia)).
    sep_apply_l_atomic
      (int_full_snoc_cell_merge__overlap_prefix_construction
         pref i prefix (snd (Znth i sorted inhabitant)) ltac:(lia)).
    replace (nb - (i + 1)) with (nb - i - 1) by lia.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    all: try (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
    rewrite Hnth in *.
    rewrite <- (Z.max_r
      (Znth (i - 1) prefix 0) (snd (Znth i sorted (0, 0)))) by lia.
    apply prefix_right_maxima_snoc__overlap_prefix_construction; [lia | assumption].
Qed.

Lemma proof_of_overlap_entail_wit_4 : overlap_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hi : i = nb) by lia.
  Exists sorted prefix.
  rewrite Hi in *.
  replace (nb - nb) with 0 by lia.
  rewrite IntArray.undef_full_empty.
  split_pure_spatial.
  - cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures.
    all: dump_pre_spatial.
    all: try lia; try assumption.
    apply directed_overlap_maximum_prefix_zero__overlap_prefix_construction.
Qed.

Lemma proof_of_overlap_entail_wit_5_split_goal_1 : overlap_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH12.
  apply upper_bound_bracket_initial__overlap_binary_search.
Qed.

Lemma proof_of_overlap_entail_wit_5 : overlap_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_overlap_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_overlap_entail_wit_6 : overlap_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmid_bounds : lo <= (lo + hi) ÷ 2 < hi).
  {
    rewrite zdiv_equiv by lia.
    pose proof (Z.div_mod (lo + hi) 2 ltac:(lia)) as Hdiv.
    pose proof (Z.mod_pos_bound (lo + hi) 2 ltac:(lia)) as Hmod.
    lia.
  }
  assert (Hmid_array : 0 <= (lo + hi) ÷ 2 < nb) by lia.
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         b nb sorted ((lo + hi) ÷ 2) inhabitant
         PreH15 Hmid_array).
    unfold store_segment.
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left inhabitant))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left inhabitant)).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left inhabitant))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left inhabitant)).
    change (&(((b + ((lo + hi) ÷ 2) * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth ((lo + hi) ÷ 2) sorted inhabitant))
      with (&(((b + ((lo + hi) ÷ 2) * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    change (&(((b + ((lo + hi) ÷ 2) * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth ((lo + hi) ÷ 2) sorted inhabitant))
      with (&(((b + ((lo + hi) ÷ 2) * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    cancel ((&(((a + (i * sizeof ("Seg"))))
                  # "Seg" ->ₛ "l")) # Int
              |-> fst (Znth i left inhabitant)).
    cancel ((&(((a + (i * sizeof ("Seg"))))
                  # "Seg" ->ₛ "r")) # Int
              |-> snd (Znth i left inhabitant)).
    cancel ((&(((b + (((lo + hi) ÷ 2) * sizeof ("Seg"))))
                  # "Seg" ->ₛ "l")) # Int
              |-> fst (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    cancel ((&(((b + (((lo + hi) ÷ 2) * sizeof ("Seg"))))
                  # "Seg" ->ₛ "r")) # Int
              |-> snd (Znth ((lo + hi) ÷ 2) sorted inhabitant)).
    cancel (SegArray.full a i (sublist 0 i left)).
    cancel (SegArray.full
      (a + (i + 1) * sizeof ("Seg"))
      (na - i - 1) (sublist (i + 1) na left)).
    cancel (SegArray.full b ((lo + hi) ÷ 2)
      (sublist 0 ((lo + hi) ÷ 2) sorted)).
    cancel (SegArray.full
      (b + (((lo + hi) ÷ 2) + 1) * sizeof ("Seg"))
      (nb - ((lo + hi) ÷ 2) - 1)
      (sublist (((lo + hi) ÷ 2) + 1) nb sorted)).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; try lia; int_auto.
Qed.

Lemma proof_of_overlap_entail_wit_7_1 : overlap_entail_wit_7_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmd_default :
    Znth md sorted inhabitant = Znth md sorted (0, 0)).
  {
    apply Znth_indep.
    rewrite PreH16.
    lia.
  }
  assert (Hmd_key :
    fst (Znth md sorted (0, 0)) <=
    fst (Znth i left inhabitant)).
  { rewrite <- Hmd_default. lia. }
  assert (Hbracket :
    UpperBoundBracket sorted (fst (Znth i left inhabitant))
      (md + 1) hi).
  {
    eapply upper_bound_bracket_advance_lo__overlap_binary_search.
    - exact PreH21.
    - exact PreH24.
    - exact PreH10.
    - exact PreH11.
    - exact PreH12.
    - rewrite PreH16. exact PreH13.
    - exact Hmd_key.
  }
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((b + md * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth md sorted inhabitant))
      with (&(((b + md * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth md sorted inhabitant)).
    change (&(((b + md * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth md sorted inhabitant))
      with (&(((b + md * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth md sorted inhabitant)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted md inhabitant PreH16 ltac:(lia)).
    cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_7_2 : overlap_entail_wit_7_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hmd_default :
    Znth md sorted inhabitant = Znth md sorted (0, 0)).
  {
    apply Znth_indep.
    rewrite PreH16.
    lia.
  }
  assert (Hkey_md :
    fst (Znth i left inhabitant) <
    fst (Znth md sorted (0, 0))).
  { rewrite <- Hmd_default. lia. }
  assert (Hbracket :
    UpperBoundBracket sorted (fst (Znth i left inhabitant))
      lo md).
  {
    eapply upper_bound_bracket_lower_hi__overlap_binary_search.
    - exact PreH21.
    - exact PreH24.
    - exact PreH10.
    - exact PreH11.
    - exact PreH12.
    - rewrite PreH16. exact PreH13.
    - exact Hkey_md.
  }
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((b + md * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth md sorted inhabitant))
      with (&(((b + md * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth md sorted inhabitant)).
    change (&(((b + md * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth md sorted inhabitant))
      with (&(((b + md * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth md sorted inhabitant)).
    sep_apply_l_atomic
      (seg_array_full_merge_at_flat__overlap_binary_search
         b nb sorted md inhabitant PreH16 ltac:(lia)).
    cancel (SegArray.full a na left).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_8 : overlap_entail_wit_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists sorted prefix.
  split_pure_spatial.
  - sep_apply_l_atomic
      (seg_array_full_split_at__overlap_binary_search
         a na left i inhabitant (eq_sym PreH2) ltac:(lia)).
    unfold store_segment.
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left inhabitant))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left inhabitant)).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left inhabitant))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left inhabitant)).
    cancel ((&(((a + (i * sizeof ("Seg"))))
                  # "Seg" ->ₛ "l")) # Int
              |-> fst (Znth i left inhabitant)).
    cancel ((&(((a + (i * sizeof ("Seg"))))
                  # "Seg" ->ₛ "r")) # Int
              |-> snd (Znth i left inhabitant)).
    cancel (SegArray.full a i (sublist 0 i left)).
    cancel (SegArray.full
      (a + (i + 1) * sizeof ("Seg"))
      (na - i - 1) (sublist (i + 1) na left)).
    cancel (SegArray.full b nb sorted).
    cancel (IntArray.full pref nb prefix).
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_1 : overlap_entail_wit_9_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left (0, 0))).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left (0, 0))).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_prefix_grow__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi) (best := best); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_2 : overlap_entail_wit_9_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left (0, 0))).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left (0, 0))).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_left_grow__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi) (best := best); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_3 : overlap_entail_wit_9_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left (0, 0))).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left (0, 0))).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_prefix_keep__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_4 : overlap_entail_wit_9_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left (0, 0))).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left (0, 0))).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_left_keep__overlap_directed_scan_step
      with (sorted := sorted) (prefix := prefix) (limit := nb)
           (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_entail_wit_9_5 : overlap_entail_wit_9_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hindex : 0 <= i < Zlength left) by lia.
  assert (Hdefault : Znth i left inhabitant = Znth i left (0, 0)).
  { apply Znth_indep. exact Hindex. }
  rewrite Hdefault in *.
  pose proof (segments_bounded_znth_bounds__priority_overlap_safety_bounds
    left i (0, 0) ltac:(assumption) Hindex) as Hbounds.
  Exists sorted prefix.
  split_pure_spatial.
  - cancel (IntArray.full pref nb prefix).
    cancel (SegArray.full b nb sorted).
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")) with (sizeof("Seg")).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> fst (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> fst (Znth i left (0, 0))).
    change (&(((a + i * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> snd (Znth i left (0, 0)))
      with (&(((a + i * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> snd (Znth i left (0, 0))).
    sep_apply_r_atomic (seg_array_full_merge_at_flat__overlap_binary_search
      a na left i (0, 0) ltac:(lia) ltac:(lia)).
    repeat progress cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    eapply directed_overlap_step_empty_keep__overlap_directed_scan_step
      with (sorted := sorted) (lo := lo) (hi := hi); eauto; lia.
Qed.

Lemma proof_of_overlap_return_wit_1_split_goal_1 : overlap_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold DirectedOverlapMaximum.
  replace (Zlength left) with i by lia.
  assumption.
Qed.

Lemma proof_of_overlap_return_wit_1 : overlap_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_overlap_return_wit_1_split_goal_1.
Qed.

Lemma proof_of_overlap_return_wit_2_split_goal_1 : overlap_return_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply directed_overlap_maximum_empty_left__overlap_returns_and_contract.
  lia.
Qed.

Lemma proof_of_overlap_return_wit_2_split_goal_2 : overlap_return_wit_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_overlap_return_wit_2 : overlap_return_wit_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_return_wit_2_split_goal_1.
  - Goal_apply proof_of_overlap_return_wit_2_split_goal_2.
Qed.

Lemma proof_of_overlap_return_wit_3_split_goal_1 : overlap_return_wit_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply directed_overlap_maximum_empty_right__overlap_returns_and_contract.
  lia.
Qed.

Lemma proof_of_overlap_return_wit_3_split_goal_2 : overlap_return_wit_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_overlap_return_wit_3 : overlap_return_wit_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_overlap_return_wit_3_split_goal_1.
  - Goal_apply proof_of_overlap_return_wit_3_split_goal_2.
Qed.

Lemma proof_of_overlap_partial_solve_wit_1_pure_split_goal_1 : overlap_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_overlap_partial_solve_wit_1_pure : overlap_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  pose proof (@proof_of_overlap_partial_solve_wit_1_pure_split_goal_1 left right a na b nb PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13 PreH14) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists (@nil (Z * Z)) (@nil (Z * Z)).
  pose proof
    (solver_scan_state_zero__solver_initialization_and_frame values b_data)
    as Hzero.
  destruct Hzero as [Hscan [Hbound1 Hbound2]].
  pose proof (indexed_seg_empty (store_segment retval) 0 0) as Hempty_x.
  change (SegArray.full retval 0 nil = (“ 0 = 0 ” && emp)) in Hempty_x.
  pose proof (indexed_seg_empty (store_segment retval_2) 0 0) as Hempty_y.
  change (SegArray.full retval_2 0 nil = (“ 0 = 0 ” && emp)) in Hempty_y.
  rewrite Hempty_x, Hempty_y.
  rewrite Z.mul_0_l, !Z.add_0_r, Z.sub_0_r.
  split_pure_spatial.
  - cancel (IntArray.full a n values).
    cancel (IntArray.full b n b_data).
    asrt_simpl.
    cancel (SegArray.undef_full retval_2 n).
    cancel (SegArray.undef_full retval n).
  - split_pures; dump_pre_spatial; simpl in *; try lia; eauto.
    + intros k Hk. apply PreH6. lia.
    + intros k Hk. apply PreH7. lia.
Qed.

Lemma proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists increasing decreasing.
  change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
    with (sizeof("Seg")).
  split_pure_spatial.
  - cancel (IntArray.full b n b_data).
    cancel (IntArray.full a n values).
    cancel (SegArray.full x nx increasing).
    cancel (SegArray.full y ny decreasing).
    cancel (SegArray.undef_full (y + ny * sizeof("Seg")) (n - ny)).
    pose proof (indexed_undef_full_unfold
      (undef_segment (x + nx * sizeof("Seg"))) (n - nx) ltac:(lia)) as Hopen.
    change (SegArray.undef_full (x + nx * sizeof("Seg")) (n - nx) --||--
      undef_segment (x + nx * sizeof("Seg")) 0 **
      indexed_undef_seg (undef_segment (x + nx * sizeof("Seg")))
        1 (n - nx) (Z.to_nat (n - nx - 1))) in Hopen.
    rewrite Hopen.
    pose proof (undef_segment_rec_shift__solver_initialization_and_frame
      (Z.to_nat (n - nx - 1)) (x + nx * sizeof("Seg")) 1 1 (n - nx)) as Htail.
    change (indexed_undef_seg (undef_segment (x + nx * sizeof("Seg")))
      1 (n - nx) (Z.to_nat (n - nx - 1)) |--
      SegArray.undef_full (x + nx * sizeof("Seg") + 1 * sizeof("Seg"))
        (n - nx - 1)) in Htail.
    sep_apply_l_atomic Htail.
    replace (x + nx * sizeof("Seg") + 1 * sizeof("Seg"))
      with (x + (nx + 1) * sizeof("Seg")) by lia.
    cancel (SegArray.undef_full (x + (nx + 1) * sizeof("Seg")) (n - nx - 1)).
    change (&(((x + nx * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |->_)
      with (&(((x + nx * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |->_).
    change (&(((x + nx * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |->_)
      with (&(((x + nx * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |->_).
    unfold undef_segment.
    rewrite Z.mul_0_l.
    simpl eval_addr_expr.
    rewrite !Z.add_0_r.
    cancel.
  - split_pures; dump_pre_spatial; try lia; eauto.
Qed.

Lemma proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists increasing decreasing.
  change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
    with (sizeof("Seg")).
  split_pure_spatial.
  - cancel (IntArray.full b n b_data).
    cancel (IntArray.full a n values).
    cancel (SegArray.full x nx increasing).
    cancel (SegArray.full y ny decreasing).
    cancel (SegArray.undef_full (x + nx * sizeof("Seg")) (n - nx)).
    pose proof (indexed_undef_full_unfold
      (undef_segment (y + ny * sizeof("Seg"))) (n - ny) ltac:(lia)) as Hopen.
    change (SegArray.undef_full (y + ny * sizeof("Seg")) (n - ny) --||--
      undef_segment (y + ny * sizeof("Seg")) 0 **
      indexed_undef_seg (undef_segment (y + ny * sizeof("Seg")))
        1 (n - ny) (Z.to_nat (n - ny - 1))) in Hopen.
    rewrite Hopen.
    pose proof (undef_segment_rec_shift__solver_initialization_and_frame
      (Z.to_nat (n - ny - 1)) (y + ny * sizeof("Seg")) 1 1 (n - ny)) as Htail.
    change (indexed_undef_seg (undef_segment (y + ny * sizeof("Seg")))
      1 (n - ny) (Z.to_nat (n - ny - 1)) |--
      SegArray.undef_full (y + ny * sizeof("Seg") + 1 * sizeof("Seg"))
        (n - ny - 1)) in Htail.
    sep_apply_l_atomic Htail.
    replace (y + ny * sizeof("Seg") + 1 * sizeof("Seg"))
      with (y + (ny + 1) * sizeof("Seg")) by lia.
    cancel (SegArray.undef_full (y + (ny + 1) * sizeof("Seg")) (n - ny - 1)).
    change (&(((y + ny * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |->_)
      with (&(((y + ny * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |->_).
    change (&(((y + ny * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |->_)
      with (&(((y + ny * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |->_).
    unfold undef_segment.
    rewrite Z.mul_0_l.
    simpl eval_addr_expr.
    rewrite !Z.add_0_r.
    cancel.
  - split_pures; dump_pre_spatial; try lia; eauto.
Qed.

Lemma proof_of_solver_entail_wit_4_1 : solver_entail_wit_4_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Ha.
  pose proof (PreH6 i ltac:(lia)) as Hb.
  Exists (increasing ++ [(Znth i values 0, Znth i b_data 0)])%list decreasing.
  split_pure_spatial.
  - replace (n - (nx + 1)) with (n - nx - 1) by lia.
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((x + nx * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> Znth i values 0)
      with (&(((x + nx * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> Znth i values 0).
    change (&(((x + nx * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> Znth i b_data 0)
      with (&(((x + nx * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> Znth i b_data 0).
    sep_apply (segarray_full_snoc_lr__solver_scan_transitions_and_exit x nx increasing (Znth i values 0) (Znth i b_data 0) ltac:(lia)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + replace (base - d) with (base + (Znth i b_data 0 - Znth i values 0)) by lia.
      apply solver_scan_state_step_lt__solver_scan_transitions_and_exit; assumption || lia.
    + apply segments_bounded_snoc__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_2 : solver_entail_wit_4_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  pose proof (PreH5 i ltac:(lia)) as Ha.
  pose proof (PreH6 i ltac:(lia)) as Hb.
  Exists increasing (decreasing ++ [(Znth i b_data 0, Znth i values 0)])%list.
  split_pure_spatial.
  - replace (n - (ny + 1)) with (n - ny - 1) by lia.
    change (sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      with (sizeof("Seg")).
    change (&(((y + ny * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "l") # Int |-> Znth i b_data 0)
      with (&(((y + ny * sizeof("Seg"))) # "Seg" ->ₛ "l") # Int |-> Znth i b_data 0).
    change (&(((y + ny * sizeof("Seg"))) # struct "anonymous P087_1513F_swapping_problem struct 1" ->ₛ "r") # Int |-> Znth i values 0)
      with (&(((y + ny * sizeof("Seg"))) # "Seg" ->ₛ "r") # Int |-> Znth i values 0).
    sep_apply (segarray_full_snoc_lr__solver_scan_transitions_and_exit y ny decreasing (Znth i b_data 0) (Znth i values 0) ltac:(lia)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + replace (base + d) with (base + (Znth i values 0 - Znth i b_data 0)) by lia.
      apply solver_scan_state_step_gt__solver_scan_transitions_and_exit; assumption || lia.
    + apply segments_bounded_snoc__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_3_split_goal_1 : solver_entail_wit_4_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply solver_scan_state_step_eq__solver_scan_transitions_and_exit; assumption || lia.
Qed.

Lemma proof_of_solver_entail_wit_4_3 : solver_entail_wit_4_3.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_solver_entail_wit_4_3_split_goal_1.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_1 : solver_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_2 : solver_entail_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_3 : solver_entail_wit_5_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_4 : solver_entail_wit_5_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_5 : solver_entail_wit_5_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  dump_pre_spatial.
  try rewrite <- Hinc; try rewrite <- Hdec; auto; lia.
Qed.

Lemma proof_of_solver_entail_wit_5_split_goal_spatial : solver_entail_wit_5_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | Hstate : SolverScanState ?a ?b ?i ?base ?inc ?dec |- _ =>
    assert (Hi : i = Zlength a) by lia;
    pose proof (solver_scan_state_at_length__solver_scan_transitions_and_exit
      a b i base inc dec Hi Hstate) as [Hinc [Hdec Hbase]]
  end.
  replace n with (Zlength values) by lia.
  rewrite Hinc, Hdec.
  cancel.
Qed.















Lemma proof_of_solver_entail_wit_5 : solver_entail_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_spatial.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_2.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_3.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_4.
  - Goal_apply proof_of_solver_entail_wit_5_split_goal_5.
Qed.

Lemma proof_of_solver_entail_wit_6_1_split_goal_1 : solver_entail_wit_6_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply spec_from_swapping_overlap_maximum__solver_final_maximum_and_spec;
    [eassumption | eassumption |].
  eapply swapping_overlap_maximum_from_directed__solver_final_maximum_and_spec with (reverse := retval_2).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_1_split_goal_2 : solver_entail_wit_6_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply swapping_overlap_maximum_from_directed__solver_final_maximum_and_spec with (reverse := retval_2).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_1 : solver_entail_wit_6_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_1_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_1_split_goal_2.
Qed.

Lemma proof_of_solver_entail_wit_6_2_split_goal_1 : solver_entail_wit_6_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply spec_from_swapping_overlap_maximum__solver_final_maximum_and_spec;
    [eassumption | eassumption |].
  eapply swapping_overlap_maximum_from_directed_reverse__solver_final_maximum_and_spec with (forward := retval).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_2_split_goal_2 : solver_entail_wit_6_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst n.
  eapply swapping_overlap_maximum_from_directed_reverse__solver_final_maximum_and_spec with (forward := retval).
  - eassumption.
  - eapply directed_overlap_maximum_permutation_left__solver_final_maximum_and_spec.
    + apply Permutation_sym. eassumption.
    + eassumption.
  - lia.
Qed.

Lemma proof_of_solver_entail_wit_6_2 : solver_entail_wit_6_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_entail_wit_6_2_split_goal_1.
  - Goal_apply proof_of_solver_entail_wit_6_2_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure_split_goal_1 : solver_partial_solve_wit_1_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_1_pure : solver_partial_solve_wit_1_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_1_pure_split_goal_1 values b_data n a b retval PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure_split_goal_1 : solver_partial_solve_wit_2_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_solver_partial_solve_wit_2_pure : solver_partial_solve_wit_2_pure.
Proof.
  aggressive_pre_process.
  - pose proof (@proof_of_solver_partial_solve_wit_2_pure_split_goal_1 values b_data n a b PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8) as Hinstantiated. Goal_apply Hinstantiated.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_1 : solver_partial_solve_wit_11_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; pose proof (Zlength_nonneg decreasing_after); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure_split_goal_2 : solver_partial_solve_wit_11_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec ny n) as [Hbound | Hbound].
  - dump_pre_spatial. lia.
  - assert (Hzero : Z.to_nat (n - ny) = 0%nat) by lia.
    pose proof (indexed_undef_seg_empty
      (undef_segment (y + ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))
      0 (n - ny)) as Hempty.
    rewrite <- Hzero in Hempty.
    change (SegArray.undef_full
      (y + ny * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      (n - ny) = (“ 0 = n - ny ” && emp)) in Hempty.
    rewrite Hempty.
    Intros_p Hlength. dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_11_pure : solver_partial_solve_wit_11_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_11_pure_split_goal_2.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_1 : solver_partial_solve_wit_12_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial; pose proof (Zlength_nonneg increasing_after); lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure_split_goal_2 : solver_partial_solve_wit_12_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct (Z_le_gt_dec nx n) as [Hbound | Hbound].
  - dump_pre_spatial. lia.
  - assert (Hzero : Z.to_nat (n - nx) = 0%nat) by lia.
    pose proof (indexed_undef_seg_empty
      (undef_segment (x + nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1")))
      0 (n - nx)) as Hempty.
    rewrite <- Hzero in Hempty.
    change (SegArray.undef_full
      (x + nx * sizeof(struct "anonymous P087_1513F_swapping_problem struct 1"))
      (n - nx) = (“ 0 = n - nx ” && emp)) in Hempty.
    rewrite Hempty.
    Intros_p Hlength. dump_pre_spatial. lia.
Qed.

Lemma proof_of_solver_partial_solve_wit_12_pure : solver_partial_solve_wit_12_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_1.
  - Goal_apply proof_of_solver_partial_solve_wit_12_pure_split_goal_2.
Qed.

