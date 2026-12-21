From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2007.P1097 Require Import P1097_goal.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2007.P1097.P1097_lib.
Local Open Scope sac.

Lemma proof_of_sift_down_safety_wit_1 : sift_down_safety_wit_1.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_2 : sift_down_safety_wit_2.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_3 : sift_down_safety_wit_3.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_4 : sift_down_safety_wit_4.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_5 : sift_down_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_6 : sift_down_safety_wit_6.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_7 : sift_down_safety_wit_7.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_8 : sift_down_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_9 : sift_down_safety_wit_9.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_10 : sift_down_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_11 : sift_down_safety_wit_11.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_12 : sift_down_safety_wit_12.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_13 : sift_down_safety_wit_13.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_safety_wit_14 : sift_down_safety_wit_14.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sift_down_partial_solve_wit_1 : sift_down_partial_solve_wit_1.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_2 : sift_down_partial_solve_wit_2.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_3 : sift_down_partial_solve_wit_3.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_4 : sift_down_partial_solve_wit_4.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_5 : sift_down_partial_solve_wit_5.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_6 : sift_down_partial_solve_wit_6.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_7 : sift_down_partial_solve_wit_7.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_8 : sift_down_partial_solve_wit_8.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_9 : sift_down_partial_solve_wit_9.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_10 : sift_down_partial_solve_wit_10.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_11 : sift_down_partial_solve_wit_11.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_12 : sift_down_partial_solve_wit_12.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_13 : sift_down_partial_solve_wit_13.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_14 : sift_down_partial_solve_wit_14.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_15 : sift_down_partial_solve_wit_15.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_16 : sift_down_partial_solve_wit_16.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_17 : sift_down_partial_solve_wit_17.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_18 : sift_down_partial_solve_wit_18.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_19 : sift_down_partial_solve_wit_19.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sift_down_partial_solve_wit_20 : sift_down_partial_solve_wit_20.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_safety_wit_1 : sort_values_safety_wit_1.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_2 : sort_values_safety_wit_2.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_3 : sort_values_safety_wit_3.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_4 : sort_values_safety_wit_4.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_5 : sort_values_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_6 : sort_values_safety_wit_6.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_8 : sort_values_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_9 : sort_values_safety_wit_9.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_10 : sort_values_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_11 : sort_values_safety_wit_11.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_12 : sort_values_safety_wit_12.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_13 : sort_values_safety_wit_13.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_safety_wit_14 : sort_values_safety_wit_14.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_sort_values_partial_solve_wit_1 : sort_values_partial_solve_wit_1.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_partial_solve_wit_2 : sort_values_partial_solve_wit_2.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_partial_solve_wit_3 : sort_values_partial_solve_wit_3.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_partial_solve_wit_4 : sort_values_partial_solve_wit_4.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_partial_solve_wit_5 : sort_values_partial_solve_wit_5.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_partial_solve_wit_6 : sort_values_partial_solve_wit_6.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_safety_wit_1 : count_frequencies_safety_wit_1.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_2 : count_frequencies_safety_wit_2.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_3 : count_frequencies_safety_wit_3.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_4 : count_frequencies_safety_wit_4.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_5 : count_frequencies_safety_wit_5.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_7 : count_frequencies_safety_wit_7.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_8 : count_frequencies_safety_wit_8.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_9 : count_frequencies_safety_wit_9.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_safety_wit_11 : count_frequencies_safety_wit_11.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros;
apply dump_spatial_left; try unfold Int.max_signed, Int.min_signed in *;
try (assert (Z.quot n 2 <= 200000) by (apply Z.quot_le_upper_bound; lia));
lia. Qed.

Lemma proof_of_count_frequencies_entail_wit_3 : count_frequencies_entail_wit_3.
Proof. Unfold; intros.
assert (Hrun : forall i : Z, start <= i < end_ + 1 -> Znth i sorted 0 = value).
{ intros i Hi. destruct (Z.eq_dec i end_) as [->|Hneq]; [exact PreH1 | apply PreH13; lia]. }
Exists sorted keys frequencies.
let rec close := lazymatch goal with
  | |- _ |-- coq_prop _ => apply dump_spatial_left; first [assumption | lia]
  | |- _ |-- _ && _ => apply _derivable1_andp_intros; close
  | |- _ |-- _ => apply derivable1_refl
  end in close. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_1 : count_frequencies_partial_solve_wit_1.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_2 : count_frequencies_partial_solve_wit_2.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_3 : count_frequencies_partial_solve_wit_3.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_4 : count_frequencies_partial_solve_wit_4.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_5 : count_frequencies_partial_solve_wit_5.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_6 : count_frequencies_partial_solve_wit_6.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_count_frequencies_partial_solve_wit_7 : count_frequencies_partial_solve_wit_7.
Proof. first [let Hp := fresh in intro Hp; clear Hp; Unfold; intros | Unfold; intros];
let rec branches := lazymatch goal with
  | |- _ \/ _ => first [solve [left; Unfold; intros; branches] | right; Unfold; intros; branches]
  | |- _ |-- ?R => lazymatch R with
      | coq_prop ?P => apply dump_spatial_left; first [assumption | lia |
          assert (Z.quot n 2 <= n) by (apply Z.quot_le_upper_bound; lia); lia
          | unfold SiftReady; split; [intros p c Hp Hneq Hc Hedge; eapply PreH7; eauto; lia
            | intros p c Hp Hc Hedge Hnext; unfold HeapChild in Hedge; lia]]
      | ?A && ?B => apply _derivable1_andp_intros; branches
      | context [IntArray.missing_i ?p ?i 0 ?n ?l] =>
          sep_apply (IntArray.full_split_to_missing_i p i n l 0);
          [first [solve [entailer!] |
              sep_apply (store_int_undef_store_int (p + i * sizeof(INT)) (Znth i l 0)); entailer!] | lia]
      | _ => entailer!
      end
  end in branches. Qed.

Lemma proof_of_sort_values_safety_wit_7 : sort_values_safety_wit_7.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_sort_values_safety_wit_15 : sort_values_safety_wit_15.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_count_frequencies_safety_wit_6 : count_frequencies_safety_wit_6.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_count_frequencies_safety_wit_10 : count_frequencies_safety_wit_10.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.

Lemma proof_of_count_frequencies_safety_wit_12 : count_frequencies_safety_wit_12.
Proof. Unfold; intros; repeat apply _derivable1_andp_intros; apply dump_spatial_left; lia || int_auto. Qed.
