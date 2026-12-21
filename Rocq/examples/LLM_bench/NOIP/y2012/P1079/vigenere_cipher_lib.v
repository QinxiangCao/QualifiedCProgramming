From Stdlib Require Import ZArith List.
Require Import AUXLib.ListLib.
Import ListNotations.
Local Open Scope Z_scope.

(* Signature: vigenere_decrypt(key_len,n,key,cipher,plain) writes n ASCII codes.
   Preconditions: the key has 1..100 letters, ciphertext has 1..1000 letters;
   both consist of codes in [65,90] or [97,122].
   Output: plaintext has ciphertext length and case at every position, and
   applying the supplied Vigenere addition table with the cyclic key gives
   the ciphertext. The letter range makes this inverse unique. *)
Definition Letters (letters : list Z) : Prop :=
  forall j, 0 <= j < Zlength letters ->
    65 <= Znth j letters 0 <= 90 \/ 97 <= Znth j letters 0 <= 122.

Definition VigenerePlaintext (key cipher plain : list Z) : Prop :=
  Zlength plain = Zlength cipher /\
  forall j, 0 <= j < Zlength cipher ->
    exists base key_base,
      (base = 65 \/ base = 97) /\
      (key_base = 65 \/ key_base = 97) /\
      base <= Znth j plain 0 < base + 26 /\
      base <= Znth j cipher 0 < base + 26 /\
      key_base <= Znth (j mod Zlength key) key 0 < key_base + 26 /\
      (Znth j plain 0 - base +
        (Znth (j mod Zlength key) key 0 - key_base)) mod 26 =
        Znth j cipher 0 - base.

From Stdlib Require Import Lia.
Lemma inverse_step__semantic_append : forall a s : Z,
  0 <= a < 26 -> 0 <= s < 26 ->
  let p := Z.rem (a - s + 26) 26 in
  0 <= p < 26 /\ (p + s) mod 26 = a.
Proof.
  intros a s Ha Hs. cbv zeta.
  rewrite Z.rem_mod_nonneg by lia.
  split.
  - apply Z.mod_pos_bound. lia.
  - rewrite Z.add_mod_idemp_l by lia.
    replace (a - s + 26 + s) with (a + 1 * 26) by ring.
    rewrite Z.mod_add by lia.
    apply Z.mod_small. exact Ha.
Qed.
Lemma plaintext_append__semantic_append : forall ks cs ps i c,
  0 <= i < Zlength cs -> Zlength ps = i ->
  VigenerePlaintext ks (sublist 0 i cs) ps ->
  (exists base key_base,
    (base = 65 \/ base = 97) /\
    (key_base = 65 \/ key_base = 97) /\
    base <= c < base + 26 /\
    base <= Znth i cs 0 < base + 26 /\
    key_base <= Znth (i mod Zlength ks) ks 0 < key_base + 26 /\
    (c - base + (Znth (i mod Zlength ks) ks 0 - key_base)) mod 26 =
      Znth i cs 0 - base) ->
  VigenerePlaintext ks (sublist 0 (i+1) cs) (ps ++ [c]).
Proof.
  intros ks cs ps i c Hi Hlen [Holdlen Hold] Hnew.
  unfold VigenerePlaintext. split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite Zlength_sublist in Hj by lia.
    rewrite Znth_sublist0 by lia.
    destruct (Z_lt_ge_dec j i) as [Hlt|Hge].
    + rewrite app_Znth1 by lia.
      specialize (Hold j ltac:(rewrite Zlength_sublist by lia; lia)).
      rewrite Znth_sublist0 in Hold by lia. exact Hold.
    + assert (j = i) by lia. subst j.
      rewrite app_Znth2 by lia.
      rewrite Hlen, Z.sub_diag. change (Znth 0 [c] 0) with c.
      exact Hnew.
Qed.
