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
From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Import vigenere_cipher_goal.
From SimpleC.EE.LLM_bench.NOIP.y2012.P1079 Require Import vigenere_cipher_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2012.P1079.vigenere_cipher_lib.
Local Open Scope sac.

Lemma proof_of_vigenere_decrypt_safety_wit_6_split_goal_1 : vigenere_decrypt_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_6_split_goal_2 : vigenere_decrypt_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_6 : vigenere_decrypt_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_14_split_goal_1 : vigenere_decrypt_safety_wit_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
  all: match goal with
       | |- context [Z.rem ?a 26] =>
         let Hr := fresh "Hrem" in
         assert (Hr : 0 <= Z.rem a 26 < 26) by
           (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia)
       end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_14_split_goal_2 : vigenere_decrypt_safety_wit_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
  all: match goal with
       | |- context [Z.rem ?a 26] =>
         let Hr := fresh "Hrem" in
         assert (Hr : 0 <= Z.rem a 26 < 26) by
           (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia)
       end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_14 : vigenere_decrypt_safety_wit_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_14_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_14_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_21_split_goal_1 : vigenere_decrypt_safety_wit_21_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
  all: match goal with
       | |- context [Z.rem ?a 26] =>
         let Hr := fresh "Hrem" in
         assert (Hr : 0 <= Z.rem a 26 < 26) by
           (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia)
       end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_21_split_goal_2 : vigenere_decrypt_safety_wit_21_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
  all: match goal with
       | |- context [Z.rem ?a 26] =>
         let Hr := fresh "Hrem" in
         assert (Hr : 0 <= Z.rem a 26 < 26) by
           (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia)
       end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_21 : vigenere_decrypt_safety_wit_21.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_21_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_21_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_23_split_goal_1 : vigenere_decrypt_safety_wit_23_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_23_split_goal_2 : vigenere_decrypt_safety_wit_23_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_23 : vigenere_decrypt_safety_wit_23.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_23_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_23_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_24_split_goal_1 : vigenere_decrypt_safety_wit_24_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_24_split_goal_2 : vigenere_decrypt_safety_wit_24_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: repeat match goal with
       | H : Letters ?l |- context [Znth ?j ?l 0] =>
         let Hb := fresh "Hletter" in
         pose proof (H j ltac:(lia)) as Hb;
         clear H; destruct Hb as [Hb | Hb]
       end.
  all: try lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_24 : vigenere_decrypt_safety_wit_24.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_24_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_24_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_28_split_goal_1 : vigenere_decrypt_safety_wit_28_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: match goal with
  | |- context [Z.rem ?a 26] =>
    rewrite (Z.rem_mod_nonneg a 26) by lia;
    pose proof (Z.mod_pos_bound a 26 ltac:(lia)) as Hrem
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_28_split_goal_2 : vigenere_decrypt_safety_wit_28_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: match goal with
  | |- context [Z.rem ?a 26] =>
    rewrite (Z.rem_mod_nonneg a 26) by lia;
    pose proof (Z.mod_pos_bound a 26 ltac:(lia)) as Hrem
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_28 : vigenere_decrypt_safety_wit_28.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_28_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_28_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_30_split_goal_1 : vigenere_decrypt_safety_wit_30_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_30_split_goal_2 : vigenere_decrypt_safety_wit_30_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_30 : vigenere_decrypt_safety_wit_30.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_30_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_30_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_31_split_goal_1 : vigenere_decrypt_safety_wit_31_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_31_split_goal_2 : vigenere_decrypt_safety_wit_31_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_31 : vigenere_decrypt_safety_wit_31.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_31_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_31_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_32_split_goal_1 : vigenere_decrypt_safety_wit_32_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_32_split_goal_2 : vigenere_decrypt_safety_wit_32_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 < 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hcipher;
    destruct Hcipher as [Hcipher | Hcipher]; [ | lia ]
  end.
  all: match goal with
  | H : Letters ?xs, Hguard : Znth ?j ?xs 0 >= 97 |- _ =>
    pose proof (H j ltac:(lia)) as Hkey;
    destruct Hkey as [Hkey | Hkey]; [ lia | ]
  end.
  all: lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_32 : vigenere_decrypt_safety_wit_32.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_32_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_32_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_35_split_goal_1 : vigenere_decrypt_safety_wit_35_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  match goal with
  | |- context [Z.rem ?x 26] =>
      rewrite (Z.rem_mod_nonneg x 26) by lia;
      pose proof (Z.mod_pos_bound x 26 ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_35_split_goal_2 : vigenere_decrypt_safety_wit_35_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  match goal with
  | |- context [Z.rem ?x 26] =>
      rewrite (Z.rem_mod_nonneg x 26) by lia;
      pose proof (Z.mod_pos_bound x 26 ltac:(lia))
  end.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_35 : vigenere_decrypt_safety_wit_35.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_35_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_35_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_37_split_goal_1 : vigenere_decrypt_safety_wit_37_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_37_split_goal_2 : vigenere_decrypt_safety_wit_37_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_37 : vigenere_decrypt_safety_wit_37.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_37_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_37_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_38_split_goal_1 : vigenere_decrypt_safety_wit_38_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_38_split_goal_2 : vigenere_decrypt_safety_wit_38_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end.
  dump_pre_spatial.
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_38 : vigenere_decrypt_safety_wit_38.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_38_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_38_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_39_split_goal_1 : vigenere_decrypt_safety_wit_39_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_39_split_goal_2 : vigenere_decrypt_safety_wit_39_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto);
  repeat match goal with
  | Hletters : Letters ?ls, Hguard : Znth ?ix ?ls 0 < 97 |- _ =>
      let Hb := fresh "Hletter_bounds" in
      unfold Letters in Hletters;
      pose proof (Hletters ix ltac:(lia)) as Hb;
      clear Hletters;
      destruct Hb as [[? ?] | [? ?]]; try lia
  end;
  dump_pre_spatial;
  lia.
Qed.

Lemma proof_of_vigenere_decrypt_safety_wit_39 : vigenere_decrypt_safety_wit_39.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_39_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_safety_wit_39_split_goal_2.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_1_split_goal_1 : vigenere_decrypt_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite Zsublist_nil by lia.
  unfold VigenerePlaintext. split.
  - reflexivity.
  - intros j Hj. rewrite Zlength_nil in Hj. lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_1_split_goal_2 : vigenere_decrypt_entail_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_0_l by lia; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_1_split_goal_3 : vigenere_decrypt_entail_wit_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_0_l by lia; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_1_split_goal_4 : vigenere_decrypt_entail_wit_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: reflexivity.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_1 : vigenere_decrypt_entail_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_1_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_1_split_goal_2.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_1_split_goal_3.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_1_split_goal_4.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_1 : vigenere_decrypt_entail_wit_2_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH10 in *.
  assert (Hidx : Z.rem i (Zlength ks) = i mod Zlength ks)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hidx in *.
  pose proof (PreH16 i ltac:(lia)) as Hcipher.
  pose proof (PreH15 (i mod Zlength ks) ltac:(lia)) as Hkey.
  assert (Hcipher_range : 97 <= Znth i cs 0 <= 122)
    by (destruct Hcipher; lia).
  assert (Hkey_range : 97 <= Znth (i mod Zlength ks) ks 0 <= 122)
    by (destruct Hkey; lia).
  eapply plaintext_append__semantic_append.
  - lia.
  - exact PreH12.
  - exact PreH17.
  - set (a := Znth i cs 0 - 97).
    set (s := Znth (i mod Zlength ks) ks 0 - 97).
    destruct (inverse_step__semantic_append a s ltac:(unfold a; lia)
      ltac:(unfold s; lia)) as [Hp Heq].
    exists 97, 97.
    repeat split; try tauto; try lia.
    fold a s.
    replace (Z.rem (a - s + 26) 26 + 97 - 97 + s)
      with (Z.rem (a - s + 26) 26 + s) by ring.
    exact Heq.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_2 : vigenere_decrypt_entail_wit_2_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_3 : vigenere_decrypt_entail_wit_2_1_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_4 : vigenere_decrypt_entail_wit_2_1_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_1 : vigenere_decrypt_entail_wit_2_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_2.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_3.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_1_split_goal_4.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_1 : vigenere_decrypt_entail_wit_2_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite <- PreH10 in *.
  assert (Hidx : Z.rem i (Zlength ks) = i mod Zlength ks)
    by (apply Z.rem_mod_nonneg; lia).
  rewrite Hidx in *.
  pose proof (PreH16 i ltac:(lia)) as Hcipher.
  pose proof (PreH15 (i mod Zlength ks) ltac:(lia)) as Hkey.
  assert (Hcipher_range : 97 <= Znth i cs 0 <= 122)
    by (destruct Hcipher; lia).
  assert (Hkey_range : 65 <= Znth (i mod Zlength ks) ks 0 <= 90)
    by (destruct Hkey; lia).
  eapply plaintext_append__semantic_append.
  - lia.
  - exact PreH12.
  - exact PreH17.
  - set (a := Znth i cs 0 - 97).
    set (s := Znth (i mod Zlength ks) ks 0 - 65).
    destruct (inverse_step__semantic_append a s ltac:(unfold a; lia)
      ltac:(unfold s; lia)) as [Hp Heq].
    exists 97, 65.
    repeat split; try tauto; try lia.
    fold a s.
    replace (Z.rem (a - s + 26) 26 + 97 - 97 + s)
      with (Z.rem (a - s + 26) 26 + s) by ring.
    exact Heq.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_2 : vigenere_decrypt_entail_wit_2_2_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_3 : vigenere_decrypt_entail_wit_2_2_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Z.rem_mod_nonneg by lia.
  all: pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_4 : vigenere_decrypt_entail_wit_2_2_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_2 : vigenere_decrypt_entail_wit_2_2.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_2.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_3.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_2_split_goal_4.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_1 : vigenere_decrypt_entail_wit_2_3_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hidx : Z.rem i key_len = i mod Zlength ks).
  { rewrite Z.rem_mod_nonneg by lia. f_equal. lia. }
  rewrite Hidx in *.
  assert (Hcipher : 65 <= Znth i cs 0 <= 90).
  { match goal with H : Letters cs |- _ =>
      pose proof (H i ltac:(lia)) as Hr; destruct Hr; lia end. }
  assert (Hkey : 97 <= Znth (i mod Zlength ks) ks 0 <= 122).
  { match goal with H : Letters ks |- _ =>
      pose proof (H (i mod Zlength ks) ltac:(apply Z.mod_pos_bound; lia)) as Hr;
      destruct Hr; lia end. }
  pose proof (inverse_step__semantic_append
    (Znth i cs 0 - 65) (Znth (i mod Zlength ks) ks 0 - 97)
    ltac:(lia) ltac:(lia)) as Hstep.
  cbv zeta in Hstep. destruct Hstep as [Hp Heq].
  eapply plaintext_append__semantic_append.
  - lia.
  - assumption.
  - assumption.
  - exists 65, 97. repeat split; try tauto; try lia.
    replace (Z.rem (Znth i cs 0 - 65 - (Znth (i mod Zlength ks) ks 0 - 97) + 26) 26 + 65 - 65 +
      (Znth (i mod Zlength ks) ks 0 - 97)) with
      (Z.rem (Znth i cs 0 - 65 - (Znth (i mod Zlength ks) ks 0 - 97) + 26) 26 +
      (Znth (i mod Zlength ks) ks 0 - 97)) by ring.
    exact Heq.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_2 : vigenere_decrypt_entail_wit_2_3_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia;
    pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia).
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_3 : vigenere_decrypt_entail_wit_2_3_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia;
    pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia).
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_4 : vigenere_decrypt_entail_wit_2_3_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_3 : vigenere_decrypt_entail_wit_2_3.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_2.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_3.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_3_split_goal_4.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_1 : vigenere_decrypt_entail_wit_2_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hidx : Z.rem i key_len = i mod Zlength ks).
  { rewrite Z.rem_mod_nonneg by lia. f_equal. lia. }
  rewrite Hidx in *.
  assert (Hcipher : 65 <= Znth i cs 0 <= 90).
  { match goal with H : Letters cs |- _ =>
      pose proof (H i ltac:(lia)) as Hr; destruct Hr; lia end. }
  assert (Hkey : 65 <= Znth (i mod Zlength ks) ks 0 <= 90).
  { match goal with H : Letters ks |- _ =>
      pose proof (H (i mod Zlength ks) ltac:(apply Z.mod_pos_bound; lia)) as Hr;
      destruct Hr; lia end. }
  pose proof (inverse_step__semantic_append
    (Znth i cs 0 - 65) (Znth (i mod Zlength ks) ks 0 - 65)
    ltac:(lia) ltac:(lia)) as Hstep.
  cbv zeta in Hstep. destruct Hstep as [Hp Heq].
  eapply plaintext_append__semantic_append.
  - lia.
  - assumption.
  - assumption.
  - exists 65, 65. repeat split; try tauto; try lia.
    replace (Z.rem (Znth i cs 0 - 65 - (Znth (i mod Zlength ks) ks 0 - 65) + 26) 26 + 65 - 65 +
      (Znth (i mod Zlength ks) ks 0 - 65)) with
      (Z.rem (Znth i cs 0 - 65 - (Znth (i mod Zlength ks) ks 0 - 65) + 26) 26 +
      (Znth (i mod Zlength ks) ks 0 - 65)) by ring.
    exact Heq.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_2 : vigenere_decrypt_entail_wit_2_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia;
    pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia).
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_3 : vigenere_decrypt_entail_wit_2_4_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: (rewrite Z.rem_mod_nonneg by lia;
    pose proof (Z.mod_pos_bound (i + 1) key_len ltac:(lia)); lia).
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_4 : vigenere_decrypt_entail_wit_2_4_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.

Lemma proof_of_vigenere_decrypt_entail_wit_2_4 : vigenere_decrypt_entail_wit_2_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_1.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_2.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_3.
  - Goal_apply proof_of_vigenere_decrypt_entail_wit_2_4_split_goal_4.
Qed.

Lemma proof_of_vigenere_decrypt_return_wit_1_split_goal_1 : vigenere_decrypt_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  match goal with
  | H : VigenerePlaintext ?ks (sublist 0 ?i ?cs) ?ps |- _ =>
    rewrite (sublist_self cs i ltac:(lia)) in H; exact H
  end.
Qed.

Lemma proof_of_vigenere_decrypt_return_wit_1 : vigenere_decrypt_return_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_vigenere_decrypt_return_wit_1_split_goal_1.
Qed.
