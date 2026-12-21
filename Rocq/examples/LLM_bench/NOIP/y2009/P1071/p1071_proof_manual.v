Require Import Stdlib.ZArith.ZArith.
Require Import Stdlib.Bool.Bool.
Require Import Stdlib.Strings.String.
Require Import Stdlib.Strings.Ascii.
Require Import Stdlib.Lists.List.
Require Import Corelib.Classes.RelationClasses.
Require Import Corelib.Classes.Morphisms.
Require Import Stdlib.micromega.Psatz.
Require Import Stdlib.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.LLM_bench.NOIP.y2009.P1071 Require Import p1071_goal.

Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2009.P1071.p1071_lib.
Local Open Scope sac.

Ltac qcp_try_arith := first [assumption | reflexivity | solve [int_auto] | timeout 2 lia | timeout 3 nia].

Ltac qcp_try_pure :=
  first
  [ qcp_try_arith
  | lazymatch goal with
    | |- ConsistentPrefix ?cipher ?plain 0 => apply ConsistentPrefix_zero
    | |- EarlierAgreement ?cipher ?plain ?current 0 => apply EarlierAgreement_zero
    | |- CoveredPrefix ?plain 65 => apply CoveredPrefix_at_start
    | |- SeenLetter ?plain ?letter 0 0 => apply SeenLetter_zero
    | |- DecodedPrefix ?cipher ?plain ?message ?output 0 => apply DecodedPrefix_zero
    | Hconsistent : ConsistentPrefix ?cipher ?plain ?bound,
      Hcovered : CoveredPrefix ?plain 91
      |- ValidTraining ?cipher ?plain =>
        unfold ValidTraining;
        refine (conj _ Hcovered);
        apply (ConsistentPrefix_count_eq _ _ bound (Zlength cipher) Hconsistent); lia
    | |- CandidatePrefix ?cipher ?plain ?letter 0 65 => apply CandidatePrefix_zero
    | Hprevious : EarlierAgreement ?cipher ?plain ?current ?bound,
      Hcipher : Znth ?current ?cipher 0 = Znth ?bound ?cipher 0,
      Hplain : Znth ?current ?plain 0 = Znth ?bound ?plain 0
      |- EarlierAgreement ?cipher ?plain ?current (?bound + 1) =>
        apply EarlierAgreement_succ;
          [ exact Hprevious
          | apply PairAgrees_same_both; [exact Hcipher | exact Hplain] ]
    | Hprevious : EarlierAgreement ?cipher ?plain ?current ?bound,
      Hcipher : Znth ?current ?cipher 0 <> Znth ?bound ?cipher 0,
      Hplain : Znth ?current ?plain 0 <> Znth ?bound ?plain 0
      |- EarlierAgreement ?cipher ?plain ?current (?bound + 1) =>
        apply EarlierAgreement_succ;
          [ exact Hprevious
          | apply PairAgrees_different_both; [exact Hcipher | exact Hplain] ]
    | Hprevious : ConsistentPrefix ?cipher ?plain ?bound,
      Hearlier : EarlierAgreement ?cipher ?plain ?bound ?earlier
      |- ConsistentPrefix ?cipher ?plain (?bound + 1) =>
        apply ConsistentPrefix_succ;
          [ exact Hprevious
          | replace earlier with bound in Hearlier by lia; exact Hearlier ]
    | Hvalue : Znth ?bound ?plain 0 = ?letter
      |- SeenLetter ?plain ?letter (?bound + 1) 1 =>
        apply SeenLetter_found; [lia | exact Hvalue]
    | Hprevious : SeenLetter ?plain ?letter ?bound ?seen,
      Hdifferent : Znth ?bound ?plain 0 <> ?letter
      |- SeenLetter ?plain ?letter (?bound + 1) ?seen =>
        apply SeenLetter_unfound; [exact Hprevious | exact Hdifferent]
    | Hcovered : CoveredPrefix ?plain ?letter,
      Hseen : SeenLetter ?plain ?letter ?bound ?seen,
      Hnonzero : ?seen <> 0
      |- CoveredPrefix ?plain (?letter + 1) =>
        apply CoveredPrefix_seen_succ;
          [exact Hcovered | exact Hseen | exact Hnonzero | lia]
    | Hprevious : DecodedPrefix ?cipher ?plain ?message ?output ?count
      |- DecodedPrefix ?cipher ?plain ?message ?output ?limit =>
        apply DecodedPrefix_reached; [exact Hprevious | lia | lia]
    | Hprevious : CandidatePrefix ?cipher ?plain ?letter ?bound ?candidate,
      Hvalid : ValidTraining ?cipher ?plain,
      Huppercase : Uppercase ?plain,
      Hvalue : Znth ?bound ?cipher 0 = ?letter
      |- CandidatePrefix ?cipher ?plain ?letter (?bound + 1) (Znth ?bound ?plain 0) =>
        apply CandidatePrefix_found;
          [ exact Hprevious
          | unfold ValidTraining in Hvalid; destruct Hvalid as [Hconsistent Hcovered];
            refine (ConsistentPrefix_restrict _ _ _ _ Hconsistent _); lia
          | exact Huppercase | lia | try lia | exact Hvalue ]
    | Hprevious : CandidatePrefix ?cipher ?plain ?letter ?bound ?candidate,
      Hdifferent : Znth ?bound ?cipher 0 <> ?letter
      |- CandidatePrefix ?cipher ?plain ?letter (?bound + 1) ?candidate =>
        apply CandidatePrefix_unfound; [exact Hprevious | exact Hdifferent]
    | Hlength : Zlength ?output = ?size
      |- Zlength (replace_Znth ?position ?candidate ?output) = ?size =>
        rewrite p1071_Zlength_replace_Znth; exact Hlength
    | Hplain : Znth ?leftpos ?plain 0 = Znth ?rightpos ?plain 0,
      Hcipher : Znth ?leftpos ?cipher 0 <> Znth ?rightpos ?cipher 0
      |- ~ ValidTraining ?cipher ?plain =>
        refine (ValidTraining_bad_plain cipher plain leftpos rightpos _ _ _ _ _ _);
        try lia; try eassumption
    | Hplain : Znth ?leftpos ?plain 0 <> Znth ?rightpos ?plain 0,
      Hcipher : Znth ?leftpos ?cipher 0 = Znth ?rightpos ?cipher 0
      |- ~ ValidTraining ?cipher ?plain =>
        refine (ValidTraining_bad_cipher cipher plain leftpos rightpos _ _ _ _ _ _);
        try lia; try eassumption
    | Hzero : ?seen = 0,
      Hseen : SeenLetter ?plain ?letter ?bound ?seen
      |- ~ ValidTraining ?cipher ?plain =>
        refine (ValidTraining_not_unseen cipher plain letter bound _ _ _ _);
          [ replace seen with 0 in Hseen by lia; exact Hseen
          | lia | lia | lia ]
    end
  ].

Ltac qcp_finish_spatial := first [solve [cancel] | solve [entailer!]].

Ltac qcp_array_split_then_cancel :=
  lazymatch goal with
  | |- ?antecedent |-- ?consequent =>
      lazymatch consequent with
      | context [IntArray.missing_i ?base ?index 0 ?size ?contents] =>
          sep_apply (IntArray.full_split_to_missing_i base index size contents 0);
            [ qcp_try_pure
            | first
              [ qcp_finish_spatial
              | sep_apply (store_int_undef_store_int
                  (base + index * sizeof(INT)) (Znth index contents 0));
                qcp_finish_spatial ] ]
      end
  end.

Ltac qcp_fast_parts leaf :=
  lazymatch goal with
  | |- _ |-- ?leftAssertion && ?rightAssertion =>
      apply _derivable1_andp_intros; qcp_fast_parts leaf
  | |- _ |-- “ ?property ” =>
      apply (derivable1s_coq_prop_r property); leaf
  | |- TT && emp |-- emp => apply derivable1_andp_elim2
  | _ => first [qcp_finish_spatial | qcp_array_split_then_cancel]
  end.

Ltac qcp_split_pures leaf :=
  lazymatch goal with
  | |- _ |-- ?leftAssertion && ?rightAssertion =>
      apply _derivable1_andp_intros; qcp_split_pures leaf
  | |- _ |-- “ ?property ” =>
      apply (derivable1s_coq_prop_r property); leaf
  | _ => idtac
  end.

Ltac qcp_solve_checked := intros; qcp_fast_parts qcp_try_pure.

Lemma proof_of_decode_message_entail_wit_1 : decode_message_entail_wit_1.
Proof.
  unfold decode_message_entail_wit_1; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_2 : decode_message_entail_wit_2.
Proof.
  unfold decode_message_entail_wit_2; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_3_1 : decode_message_entail_wit_3_1.
Proof.
  unfold decode_message_entail_wit_3_1; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_3_2 : decode_message_entail_wit_3_2.
Proof.
  unfold decode_message_entail_wit_3_2; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_4 : decode_message_entail_wit_4.
Proof.
  unfold decode_message_entail_wit_4; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_5 : decode_message_entail_wit_5.
Proof.
  unfold decode_message_entail_wit_5; right; intros.
  assert (training_index = training_size) as HindexEqual by lia.
  subst training_index.
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_6 : decode_message_entail_wit_6.
Proof.
  unfold decode_message_entail_wit_6; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_7_1 : decode_message_entail_wit_7_1.
Proof.
  unfold decode_message_entail_wit_7_1; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_7_2 : decode_message_entail_wit_7_2.
Proof.
  unfold decode_message_entail_wit_7_2; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_8 : decode_message_entail_wit_8.
Proof.
  unfold decode_message_entail_wit_8; right; intros.
  assert (search_index = Zlength plain_letters) as HsearchLength by lia.
  assert (CoveredPrefix plain_letters (plain_letter + 1)) as HcoveredNext by
    (eapply CoveredPrefix_seen_succ; [exact PreH16 | exact PreH19 | exact PreH1 | lia]).
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_9 : decode_message_entail_wit_9.
Proof.
  unfold decode_message_entail_wit_9; right; intros.
  assert (plain_letter = 91) as HletterEqual by lia.
  subst plain_letter.
  assert (ValidTraining cipher_letters plain_letters) as Hvalid by
    (unfold ValidTraining; split;
      [ apply (ConsistentPrefix_count_eq _ _ training_size (Zlength cipher_letters) PreH12); lia
      | exact PreH15 ]).
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_10 : decode_message_entail_wit_10.
Proof.
  unfold decode_message_entail_wit_10; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_11_1 : decode_message_entail_wit_11_1.
Proof.
  unfold decode_message_entail_wit_11_1; right; intros.
  assert (CandidatePrefix cipher_letters plain_letters (Znth position message_letters 0)
      (search_index + 1) (Znth search_index plain_letters 0)) as Hnext by
    (unfold ValidTraining in PreH13; destruct PreH13 as [Hconsistent Hcovered];
     refine (CandidatePrefix_found _ _ _ _ _ PreH19 _ PreH11 _ _ PreH1);
       [ refine (ConsistentPrefix_restrict _ _ _ _ Hconsistent _); lia
       | lia | lia ]).
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_11_2 : decode_message_entail_wit_11_2.
Proof.
  unfold decode_message_entail_wit_11_2; right; intros.
  assert (CandidatePrefix cipher_letters plain_letters (Znth position message_letters 0)
      (search_index + 1) candidate) as Hnext by
    exact (CandidatePrefix_unfound _ _ _ _ _ PreH19 PreH1).
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_entail_wit_12 : decode_message_entail_wit_12.
Proof.
  unfold decode_message_entail_wit_12; right; intros.
  assert (search_index = Zlength cipher_letters) as HsearchLength by lia.
  assert (Zlength cipher_letters = Zlength plain_letters) as HlengthEqual by lia.
  assert (65 <= Znth position message_letters 0 <= 90) as HmessageRange by
    (apply PreH11; lia).
  unfold ValidTraining in PreH12; destruct PreH12 as [Hconsistent Hcovered].
  assert (ConsistentPrefix cipher_letters plain_letters search_index) as HconsistentSearch by
    (refine (ConsistentPrefix_restrict _ _ (Zlength cipher_letters) search_index Hconsistent _); lia).
  destruct (CandidatePrefix_complete cipher_letters plain_letters
      (Znth position message_letters 0) search_index candidate PreH18 HconsistentSearch
      HsearchLength HlengthEqual PreH9 Hcovered HmessageRange)
    as [trainIndex [HtrainRange [HcipherValue HplainValue]]].
  assert (DecodedPrefix cipher_letters plain_letters message_letters
      (replace_Znth position candidate output_values) (position + 1)) as HdecodedNext by
    (refine (DecodedPrefix_succ cipher_letters plain_letters message_letters
      output_values position candidate trainIndex PreH17 HtrainRange
      HcipherValue HplainValue _ _); lia).
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_return_wit_1 : decode_message_return_wit_1.
Proof.
  unfold decode_message_return_wit_1; right; intros.
  assert (position = message_size) as HpositionEqual by lia.
  subst position.
  qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_return_wit_2 : decode_message_return_wit_2.
Proof.
  unfold decode_message_return_wit_2; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_return_wit_3 : decode_message_return_wit_3.
Proof.
  unfold decode_message_return_wit_3; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_return_wit_4 : decode_message_return_wit_4.
Proof.
  unfold decode_message_return_wit_4; right; intros; qcp_fast_parts qcp_try_pure.
Qed.

Module CheckedAutomaticObligations.

Lemma proof_of_decode_message_safety_wit_1 : decode_message_safety_wit_1.
Proof.
  unfold decode_message_safety_wit_1; intros.
  apply _derivable1_andp_intros.
  - apply derivable1s_coq_prop_r. lia.
  - apply derivable1s_coq_prop_r. lia.
Qed.

Lemma proof_of_decode_message_safety_wit_2 : decode_message_safety_wit_2.
Proof.
  unfold decode_message_safety_wit_2; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_3 : decode_message_safety_wit_3.
Proof.
  unfold decode_message_safety_wit_3; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_4 : decode_message_safety_wit_4.
Proof.
  unfold decode_message_safety_wit_4; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_5 : decode_message_safety_wit_5.
Proof.
  unfold decode_message_safety_wit_5; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_7 : decode_message_safety_wit_7.
Proof.
  unfold decode_message_safety_wit_7; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_9 : decode_message_safety_wit_9.
Proof.
  unfold decode_message_safety_wit_9; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_11 : decode_message_safety_wit_11.
Proof.
  unfold decode_message_safety_wit_11; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_12 : decode_message_safety_wit_12.
Proof.
  unfold decode_message_safety_wit_12; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_13 : decode_message_safety_wit_13.
Proof.
  unfold decode_message_safety_wit_13; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_14 : decode_message_safety_wit_14.
Proof.
  unfold decode_message_safety_wit_14; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_15 : decode_message_safety_wit_15.
Proof.
  unfold decode_message_safety_wit_15; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_16 : decode_message_safety_wit_16.
Proof.
  unfold decode_message_safety_wit_16; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_18 : decode_message_safety_wit_18.
Proof.
  unfold decode_message_safety_wit_18; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_20 : decode_message_safety_wit_20.
Proof.
  unfold decode_message_safety_wit_20; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_21 : decode_message_safety_wit_21.
Proof.
  unfold decode_message_safety_wit_21; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_22 : decode_message_safety_wit_22.
Proof.
  unfold decode_message_safety_wit_22; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_24 : decode_message_safety_wit_24.
Proof.
  unfold decode_message_safety_wit_24; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_25 : decode_message_safety_wit_25.
Proof.
  unfold decode_message_safety_wit_25; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_26 : decode_message_safety_wit_26.
Proof.
  unfold decode_message_safety_wit_26; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_27 : decode_message_safety_wit_27.
Proof.
  unfold decode_message_safety_wit_27; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_29 : decode_message_safety_wit_29.
Proof.
  unfold decode_message_safety_wit_29; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_31 : decode_message_safety_wit_31.
Proof.
  unfold decode_message_safety_wit_31; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_safety_wit_32 : decode_message_safety_wit_32.
Proof.
  unfold decode_message_safety_wit_32; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_1 : decode_message_partial_solve_wit_1.
Proof.
  unfold decode_message_partial_solve_wit_1; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_2 : decode_message_partial_solve_wit_2.
Proof.
  unfold decode_message_partial_solve_wit_2; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_3 : decode_message_partial_solve_wit_3.
Proof.
  unfold decode_message_partial_solve_wit_3; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_4 : decode_message_partial_solve_wit_4.
Proof.
  unfold decode_message_partial_solve_wit_4; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_5 : decode_message_partial_solve_wit_5.
Proof.
  unfold decode_message_partial_solve_wit_5; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_6 : decode_message_partial_solve_wit_6.
Proof.
  unfold decode_message_partial_solve_wit_6; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_7 : decode_message_partial_solve_wit_7.
Proof.
  unfold decode_message_partial_solve_wit_7; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_8 : decode_message_partial_solve_wit_8.
Proof.
  unfold decode_message_partial_solve_wit_8; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_9 : decode_message_partial_solve_wit_9.
Proof.
  unfold decode_message_partial_solve_wit_9; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_10 : decode_message_partial_solve_wit_10.
Proof.
  unfold decode_message_partial_solve_wit_10; intros; qcp_fast_parts qcp_try_pure.
Qed.

Lemma proof_of_decode_message_partial_solve_wit_11 : decode_message_partial_solve_wit_11.
Proof.
  unfold decode_message_partial_solve_wit_11; intros.
  qcp_split_pures qcp_try_pure.
  assert (0 <= position < message_size) as HpositionRange by lia.
  pose proof (IntArray.full_split_to_missing_i decoded position
    message_size output_values 0 HpositionRange) as HdecodedSplit.
  sep_apply HdecodedSplit.
  sep_apply (store_int_undef_store_int
    (decoded + position * sizeof(INT)) (Znth position output_values 0)).
  qcp_finish_spatial.
Qed.

Lemma proof_of_decode_message_safety_wit_6 : decode_message_safety_wit_6.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_8 : decode_message_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_10 : decode_message_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_17 : decode_message_safety_wit_17.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_19 : decode_message_safety_wit_19.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_23 : decode_message_safety_wit_23.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_28 : decode_message_safety_wit_28.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_30 : decode_message_safety_wit_30.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_decode_message_safety_wit_33 : decode_message_safety_wit_33.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

End CheckedAutomaticObligations.
