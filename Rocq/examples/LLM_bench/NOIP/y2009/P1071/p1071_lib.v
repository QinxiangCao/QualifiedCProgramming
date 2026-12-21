From Stdlib Require Import ZArith List.
From AUXLib Require Import ListLib.
Import ListNotations.
Local Open Scope Z_scope.
Definition Uppercase (letters : list Z) : Prop :=
 forall index, 0 <= index < Zlength letters -> 65 <= Znth index letters 0 <= 90.
Definition PairAgrees (cipher plain : list Z) (left right : Z) : Prop :=
 (Znth left cipher 0 = Znth right cipher 0 <-> Znth left plain 0 = Znth right plain 0).
Definition ConsistentPrefix (cipher plain : list Z) (count : Z) : Prop :=
 forall left right, 0 <= left < count -> 0 <= right < left -> PairAgrees cipher plain left right.
Definition EarlierAgreement (cipher plain : list Z) (current count : Z) : Prop :=
 forall earlier, 0 <= earlier < count -> PairAgrees cipher plain current earlier.
Definition CoveredPrefix (plain : list Z) (limit : Z) : Prop :=
 forall letter, 65 <= letter < limit -> exists index, 0 <= index < Zlength plain /\ Znth index plain 0 = letter.
Definition ValidTraining (cipher plain : list Z) : Prop :=
 ConsistentPrefix cipher plain (Zlength cipher) /\ CoveredPrefix plain 91.
Definition SeenLetter (plain : list Z) (letter count seen : Z) : Prop :=
 (seen = 0 \/ seen = 1) /\ (seen = 1 <-> exists index, 0 <= index < count /\ Znth index plain 0 = letter).
Definition DecodedPrefix (cipher plain message output : list Z) (count : Z) : Prop :=
 forall position, 0 <= position < count -> exists index,
  0 <= index < Zlength cipher /\ Znth index cipher 0 = Znth position message 0 /\
  Znth position output 0 = Znth index plain 0.
Definition CandidatePrefix (cipher plain : list Z) (letter count candidate : Z) : Prop :=
 65 <= candidate <= 90 /\
 (forall index, 0 <= index < count -> Znth index cipher 0 = letter -> Znth index plain 0 = candidate) /\
 ((exists index, 0 <= index < count /\ Znth index cipher 0 = letter) \/ candidate = 65).

From Stdlib Require Import Logic.Classical_Prop.
From Stdlib Require Import micromega.Psatz.

Lemma ConsistentPrefix_zero : forall (cipher plain : list Z),
  ConsistentPrefix cipher plain 0.
Proof.
  intros cipher plain.
  unfold ConsistentPrefix.
  intros leftpos rightpos Hleft Hright.
  exfalso; lia.
Qed.

Lemma EarlierAgreement_zero : forall (cipher plain : list Z) (current : Z),
  EarlierAgreement cipher plain current 0.
Proof.
  intros cipher plain current.
  unfold EarlierAgreement.
  intros earlier Hrange.
  exfalso; lia.
Qed.

Lemma PairAgrees_same_both : forall (cipher plain : list Z) (leftpos rightpos : Z),
  Znth leftpos cipher 0 = Znth rightpos cipher 0 ->
  Znth leftpos plain 0 = Znth rightpos plain 0 ->
  PairAgrees cipher plain leftpos rightpos.
Proof.
  intros cipher plain leftpos rightpos Hcipher Hplain.
  unfold PairAgrees.
  split; intros _; assumption.
Qed.

Lemma PairAgrees_different_both : forall (cipher plain : list Z) (leftpos rightpos : Z),
  Znth leftpos cipher 0 <> Znth rightpos cipher 0 ->
  Znth leftpos plain 0 <> Znth rightpos plain 0 ->
  PairAgrees cipher plain leftpos rightpos.
Proof.
  intros cipher plain leftpos rightpos Hcipher Hplain.
  unfold PairAgrees.
  split; intro Hequal.
  - exfalso; exact (Hcipher Hequal).
  - exfalso; exact (Hplain Hequal).
Qed.

Lemma ConsistentPrefix_count_eq : forall (cipher plain : list Z) (first second : Z),
  ConsistentPrefix cipher plain first ->
  first = second ->
  ConsistentPrefix cipher plain second.
Proof.
  intros cipher plain first second Hconsistent Hequal.
  subst second.
  exact Hconsistent.
Qed.

Lemma EarlierAgreement_succ : forall (cipher plain : list Z) (current bound : Z),
  EarlierAgreement cipher plain current bound ->
  PairAgrees cipher plain current bound ->
  EarlierAgreement cipher plain current (bound + 1).
Proof.
  intros cipher plain current bound Hprevious Hlast.
  unfold EarlierAgreement.
  unfold EarlierAgreement in Hprevious.
  intros earlier Hrange.
  assert (earlier < bound \/ earlier = bound) as [Hsmaller | Hequal] by lia.
  - apply Hprevious; lia.
  - subst earlier; exact Hlast.
Qed.

Lemma ConsistentPrefix_succ : forall (cipher plain : list Z) (bound : Z),
  ConsistentPrefix cipher plain bound ->
  EarlierAgreement cipher plain bound bound ->
  ConsistentPrefix cipher plain (bound + 1).
Proof.
  intros cipher plain bound Hprevious Hearlier.
  unfold ConsistentPrefix.
  unfold ConsistentPrefix in Hprevious.
  unfold EarlierAgreement in Hearlier.
  intros leftpos rightpos Hleft Hright.
  assert (leftpos < bound \/ leftpos = bound) as [Hsmaller | Hequal] by lia.
  - apply (Hprevious leftpos rightpos); lia.
  - subst leftpos; apply (Hearlier rightpos); lia.
Qed.

Lemma CoveredPrefix_at_start : forall (plain : list Z), CoveredPrefix plain 65.
Proof.
  intros plain.
  unfold CoveredPrefix.
  intros letter Hrange.
  exfalso; lia.
Qed.

Lemma SeenLetter_zero : forall (plain : list Z) (letter : Z),
  SeenLetter plain letter 0 0.
Proof.
  intros plain letter.
  unfold SeenLetter.
  split.
  - left; lia.
  - split.
    + intro Hbad; exfalso; lia.
    + intro Hexisting; destruct Hexisting as [position [Hrange Hvalue]]; exfalso; lia.
Qed.

Lemma SeenLetter_found : forall (plain : list Z) (letter bound : Z),
  0 <= bound ->
  Znth bound plain 0 = letter ->
  SeenLetter plain letter (bound + 1) 1.
Proof.
  intros plain letter bound Hnonnegative Hvalue.
  unfold SeenLetter.
  split.
  - right; lia.
  - split.
    + intro Htrue; exists bound; split; [lia | exact Hvalue].
    + intro Hexisting; reflexivity.
Qed.

Lemma SeenLetter_unfound : forall (plain : list Z) (letter bound seen : Z),
  SeenLetter plain letter bound seen ->
  Znth bound plain 0 <> letter ->
  SeenLetter plain letter (bound + 1) seen.
Proof.
  intros plain letter bound seen Hprevious Hdifferent.
  unfold SeenLetter.
  unfold SeenLetter in Hprevious.
  destruct Hprevious as [Hbit Hiff].
  split.
  - exact Hbit.
  - split.
    + intro Hseen.
      assert (exists position, 0 <= position < bound /\ Znth position plain 0 = letter) as Hexisting
        by (apply (proj1 Hiff); exact Hseen).
      destruct Hexisting as [position [Hrange Hvalue]].
      exists position; split; [lia | exact Hvalue].
    + intro Hexisting.
      destruct Hexisting as [position [Hrange Hvalue]].
      assert (position < bound \/ position = bound) as [Hsmaller | Hequal] by lia.
      * apply (proj2 Hiff); exists position; split; [lia | exact Hvalue].
      * subst position; exfalso; exact (Hdifferent Hvalue).
Qed.

Lemma CoveredPrefix_seen_succ : forall (plain : list Z) (letter bound seen : Z),
  CoveredPrefix plain letter ->
  SeenLetter plain letter bound seen ->
  seen <> 0 ->
  bound <= Zlength plain ->
  CoveredPrefix plain (letter + 1).
Proof.
  intros plain letter bound seen Hcovered Hseen Hnonzero Hbound.
  unfold CoveredPrefix.
  unfold CoveredPrefix in Hcovered.
  unfold SeenLetter in Hseen.
  destruct Hseen as [Hbit Hiff].
  destruct Hbit as [Hzero | Hone].
  - exfalso; exact (Hnonzero Hzero).
  - intros query Hquery.
    assert (query < letter \/ query = letter) as [Hsmaller | Hequal] by lia.
    + apply Hcovered; lia.
    + subst query.
      assert (exists position, 0 <= position < bound /\ Znth position plain 0 = letter) as Hexisting
        by (apply (proj1 Hiff); exact Hone).
      destruct Hexisting as [position [Hrange Hvalue]].
      exists position; split; [lia | exact Hvalue].
Qed.

Lemma DecodedPrefix_zero : forall (cipher plain message output : list Z),
  DecodedPrefix cipher plain message output 0.
Proof.
  intros cipher plain message output.
  unfold DecodedPrefix.
  intros position Hrange.
  exfalso; lia.
Qed.

Lemma DecodedPrefix_reached : forall (cipher plain message output : list Z) (count limit : Z),
  DecodedPrefix cipher plain message output count ->
  limit <= count -> count <= limit ->
  DecodedPrefix cipher plain message output limit.
Proof.
  intros cipher plain message output count limit Hprefix Hlower Hupper.
  assert (count = limit) as Hequal by lia.
  rewrite <- Hequal.
  exact Hprefix.
Qed.

Lemma CandidatePrefix_zero : forall (cipher plain : list Z) (letter : Z),
  CandidatePrefix cipher plain letter 0 65.
Proof.
  intros cipher plain letter.
  unfold CandidatePrefix.
  split; [lia |].
  split.
  - intros position Hrange Hcipher; exfalso; lia.
  - right; lia.
Qed.

Lemma ConsistentPrefix_restrict : forall (cipher plain : list Z) (large small : Z),
  ConsistentPrefix cipher plain large ->
  small <= large ->
  ConsistentPrefix cipher plain small.
Proof.
  intros cipher plain large small Hconsistent Hle.
  unfold ConsistentPrefix in *.
  intros leftpos rightpos Hleft Hright.
  apply Hconsistent; lia.
Qed.

Lemma CandidatePrefix_found : forall (cipher plain : list Z) (letter bound candidate : Z),
  CandidatePrefix cipher plain letter bound candidate ->
  ConsistentPrefix cipher plain (bound + 1) ->
  Uppercase plain ->
  0 <= bound -> bound < Zlength plain ->
  Znth bound cipher 0 = letter ->
  CandidatePrefix cipher plain letter (bound + 1) (Znth bound plain 0).
Proof.
  intros cipher plain letter bound candidate Hprevious Hconsistent Huppercase Hnonnegative Hbelow Hcipher.
  unfold CandidatePrefix in Hprevious.
  unfold ConsistentPrefix in Hconsistent.
  unfold Uppercase in Huppercase.
  assert (forall position, 0 <= position < bound -> Znth position cipher 0 = letter ->
      Znth position plain 0 = candidate) as Hmapping by tauto.
  assert (65 <= Znth bound plain 0 <= 90) as HboundUpper by (apply Huppercase; lia).
  destruct HboundUpper as [HboundLow HboundHigh].
  unfold CandidatePrefix.
  refine (conj _ (conj _ _)).
  - lia.
  - intros position Hrange Hletter.
    assert (position < bound \/ position = bound) as [Hsmaller | Hequal] by lia.
    * assert (PairAgrees cipher plain bound position) as Hpair by (apply Hconsistent; lia).
      unfold PairAgrees in Hpair.
      assert (Znth bound plain 0 = Znth position plain 0) as Hplain by (apply (proj1 Hpair); lia).
      assert (Znth position plain 0 = candidate) as Hmapped by (apply Hmapping; [lia | exact Hletter]).
      lia.
    * subst position; reflexivity.
  - left; exists bound; split; [lia | exact Hcipher].
Qed.

Lemma CandidatePrefix_unfound : forall (cipher plain : list Z) (letter bound candidate : Z),
  CandidatePrefix cipher plain letter bound candidate ->
  Znth bound cipher 0 <> letter ->
  CandidatePrefix cipher plain letter (bound + 1) candidate.
Proof.
  intros cipher plain letter bound candidate Hprevious Hdifferent.
  unfold CandidatePrefix in Hprevious.
  assert (65 <= candidate <= 90) as HcandidateRange by tauto.
  assert (forall position, 0 <= position < bound -> Znth position cipher 0 = letter ->
      Znth position plain 0 = candidate) as Hmapping by tauto.
  assert ((exists position, 0 <= position < bound /\ Znth position cipher 0 = letter) \/
      candidate = 65) as Hexisting by tauto.
  destruct HcandidateRange as [HcandidateLow HcandidateHigh].
  unfold CandidatePrefix.
  repeat split.
  - exact HcandidateLow.
  - exact HcandidateHigh.
  - intros position Hrange Hletter.
    assert (position < bound \/ position = bound) as [Hsmaller | Hequal] by lia.
    * apply (Hmapping position); [lia | exact Hletter].
    * subst position; exfalso; exact (Hdifferent Hletter).
  - destruct Hexisting as [Hseen | Hstart].
    * left; destruct Hseen as [position [Hrange Hletter]].
      exists position; split; [lia | exact Hletter].
    * right; exact Hstart.
Qed.

Lemma PairAgrees_sym : forall (cipher plain : list Z) (leftpos rightpos : Z),
  PairAgrees cipher plain leftpos rightpos ->
  PairAgrees cipher plain rightpos leftpos.
Proof.
  intros cipher plain leftpos rightpos Hpair.
  unfold PairAgrees in *.
  split; intro Hequal.
  - symmetry. apply (proj1 Hpair). symmetry. exact Hequal.
  - symmetry. apply (proj2 Hpair). symmetry. exact Hequal.
Qed.

Lemma ConsistentPrefix_pair : forall (cipher plain : list Z) (bound leftpos rightpos : Z),
  ConsistentPrefix cipher plain bound ->
  0 <= leftpos < bound -> 0 <= rightpos < bound ->
  PairAgrees cipher plain leftpos rightpos.
Proof.
  intros cipher plain bound leftpos rightpos Hconsistent Hleft Hright.
  assert (leftpos < rightpos \/ rightpos < leftpos \/ leftpos = rightpos) as [Hlt | [Hgt | Hequal]] by lia.
  - apply PairAgrees_sym.
    apply Hconsistent; lia.
  - apply Hconsistent; lia.
  - subst rightpos.
    unfold PairAgrees.
    split; intros _; reflexivity.
Qed.

From Stdlib Require Import micromega.Psatz.

Definition p1071_alphabet : list Z :=
  [65; 66; 67; 68; 69; 70; 71; 72; 73; 74; 75; 76; 77; 78; 79; 80;
   81; 82; 83; 84; 85; 86; 87; 88; 89; 90].

Definition p1071_plain_representative
  (pos65 pos66 pos67 pos68 pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76
   pos77 pos78 pos79 pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88
   pos89 pos90 letter : Z) : Z :=
  if Z.eq_dec letter 65 then pos65 else
  if Z.eq_dec letter 66 then pos66 else
  if Z.eq_dec letter 67 then pos67 else
  if Z.eq_dec letter 68 then pos68 else
  if Z.eq_dec letter 69 then pos69 else
  if Z.eq_dec letter 70 then pos70 else
  if Z.eq_dec letter 71 then pos71 else
  if Z.eq_dec letter 72 then pos72 else
  if Z.eq_dec letter 73 then pos73 else
  if Z.eq_dec letter 74 then pos74 else
  if Z.eq_dec letter 75 then pos75 else
  if Z.eq_dec letter 76 then pos76 else
  if Z.eq_dec letter 77 then pos77 else
  if Z.eq_dec letter 78 then pos78 else
  if Z.eq_dec letter 79 then pos79 else
  if Z.eq_dec letter 80 then pos80 else
  if Z.eq_dec letter 81 then pos81 else
  if Z.eq_dec letter 82 then pos82 else
  if Z.eq_dec letter 83 then pos83 else
  if Z.eq_dec letter 84 then pos84 else
  if Z.eq_dec letter 85 then pos85 else
  if Z.eq_dec letter 86 then pos86 else
  if Z.eq_dec letter 87 then pos87 else
  if Z.eq_dec letter 88 then pos88 else
  if Z.eq_dec letter 89 then pos89 else
  if Z.eq_dec letter 90 then pos90 else 0.

Ltac p1071_alphabet_membership Hin :=
  unfold p1071_alphabet in Hin;
  simpl in Hin;
  repeat (destruct Hin as [HinEqual | Hin]; try subst; lia);
  exfalso; exact Hin.

Lemma p1071_alphabet_NoDup : NoDup p1071_alphabet.
Proof.
  unfold p1071_alphabet.
  repeat constructor.
  all: intro Hin.
  all: unfold p1071_alphabet in Hin; simpl in Hin;
       repeat (destruct Hin as [HinEqual | Hin]; try subst; lia);
       exfalso; exact Hin.
Qed.

Lemma p1071_NoDup_map_injective : forall (items : list Z) (mapping : Z -> Z),
  NoDup items ->
  (forall left right, In left items -> In right items ->
    mapping left = mapping right -> left = right) ->
  NoDup (map mapping items).
Proof.
  intros items mapping Hnodup Hinj.
  induction Hnodup as [| head tail Hnot HeadTail IH].
  - simpl; constructor.
  - simpl.
    constructor.
    + intro Hin.
      apply in_map_iff in Hin.
      destruct Hin as [item [Hvalue HitemIn]].
      apply Hnot.
      assert (head = item) as Hequal.
      { apply Hinj.
        - simpl; left; reflexivity.
        - simpl; right; exact HitemIn.
        - exact (eq_sym Hvalue). }
      subst item.
      exact HitemIn.
    + apply IH.
      intros left right HleftIn HrightIn Hvalue.
      apply Hinj.
      * simpl; right; exact HleftIn.
      * simpl; right; exact HrightIn.
      * exact Hvalue.
Qed.

Lemma p1071_representative_value : forall
  (pos65 pos66 pos67 pos68 pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76
   pos77 pos78 pos79 pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88
   pos89 pos90 : Z) (plain : list Z) (letter : Z),
  Znth pos65 plain 0 = 65 -> Znth pos66 plain 0 = 66 ->
  Znth pos67 plain 0 = 67 -> Znth pos68 plain 0 = 68 ->
  Znth pos69 plain 0 = 69 -> Znth pos70 plain 0 = 70 ->
  Znth pos71 plain 0 = 71 -> Znth pos72 plain 0 = 72 ->
  Znth pos73 plain 0 = 73 -> Znth pos74 plain 0 = 74 ->
  Znth pos75 plain 0 = 75 -> Znth pos76 plain 0 = 76 ->
  Znth pos77 plain 0 = 77 -> Znth pos78 plain 0 = 78 ->
  Znth pos79 plain 0 = 79 -> Znth pos80 plain 0 = 80 ->
  Znth pos81 plain 0 = 81 -> Znth pos82 plain 0 = 82 ->
  Znth pos83 plain 0 = 83 -> Znth pos84 plain 0 = 84 ->
  Znth pos85 plain 0 = 85 -> Znth pos86 plain 0 = 86 ->
  Znth pos87 plain 0 = 87 -> Znth pos88 plain 0 = 88 ->
  Znth pos89 plain 0 = 89 -> Znth pos90 plain 0 = 90 ->
  65 <= letter <= 90 ->
  Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
    pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
    pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) plain 0 = letter.
Proof.
  intros pos65 pos66 pos67 pos68 pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76
    pos77 pos78 pos79 pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88
    pos89 pos90 plain letter
    H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82
    H83 H84 H85 H86 H87 H88 H89 H90 Hletter.
  unfold p1071_plain_representative.
  destruct (Z.eq_dec letter 65) as [Heq65 | Hne65]; [subst; exact H65 |].
  destruct (Z.eq_dec letter 66) as [Heq66 | Hne66]; [subst; exact H66 |].
  destruct (Z.eq_dec letter 67) as [Heq67 | Hne67]; [subst; exact H67 |].
  destruct (Z.eq_dec letter 68) as [Heq68 | Hne68]; [subst; exact H68 |].
  destruct (Z.eq_dec letter 69) as [Heq69 | Hne69]; [subst; exact H69 |].
  destruct (Z.eq_dec letter 70) as [Heq70 | Hne70]; [subst; exact H70 |].
  destruct (Z.eq_dec letter 71) as [Heq71 | Hne71]; [subst; exact H71 |].
  destruct (Z.eq_dec letter 72) as [Heq72 | Hne72]; [subst; exact H72 |].
  destruct (Z.eq_dec letter 73) as [Heq73 | Hne73]; [subst; exact H73 |].
  destruct (Z.eq_dec letter 74) as [Heq74 | Hne74]; [subst; exact H74 |].
  destruct (Z.eq_dec letter 75) as [Heq75 | Hne75]; [subst; exact H75 |].
  destruct (Z.eq_dec letter 76) as [Heq76 | Hne76]; [subst; exact H76 |].
  destruct (Z.eq_dec letter 77) as [Heq77 | Hne77]; [subst; exact H77 |].
  destruct (Z.eq_dec letter 78) as [Heq78 | Hne78]; [subst; exact H78 |].
  destruct (Z.eq_dec letter 79) as [Heq79 | Hne79]; [subst; exact H79 |].
  destruct (Z.eq_dec letter 80) as [Heq80 | Hne80]; [subst; exact H80 |].
  destruct (Z.eq_dec letter 81) as [Heq81 | Hne81]; [subst; exact H81 |].
  destruct (Z.eq_dec letter 82) as [Heq82 | Hne82]; [subst; exact H82 |].
  destruct (Z.eq_dec letter 83) as [Heq83 | Hne83]; [subst; exact H83 |].
  destruct (Z.eq_dec letter 84) as [Heq84 | Hne84]; [subst; exact H84 |].
  destruct (Z.eq_dec letter 85) as [Heq85 | Hne85]; [subst; exact H85 |].
  destruct (Z.eq_dec letter 86) as [Heq86 | Hne86]; [subst; exact H86 |].
  destruct (Z.eq_dec letter 87) as [Heq87 | Hne87]; [subst; exact H87 |].
  destruct (Z.eq_dec letter 88) as [Heq88 | Hne88]; [subst; exact H88 |].
  destruct (Z.eq_dec letter 89) as [Heq89 | Hne89]; [subst; exact H89 |].
  destruct (Z.eq_dec letter 90) as [Heq90 | Hne90]; [subst; exact H90 |].
  lia.
Qed.

Lemma p1071_representative_range : forall
  (pos65 pos66 pos67 pos68 pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76
   pos77 pos78 pos79 pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88
   pos89 pos90 : Z) (plain : list Z) (letter : Z),
  0 <= pos65 < Zlength plain -> 0 <= pos66 < Zlength plain ->
  0 <= pos67 < Zlength plain -> 0 <= pos68 < Zlength plain ->
  0 <= pos69 < Zlength plain -> 0 <= pos70 < Zlength plain ->
  0 <= pos71 < Zlength plain -> 0 <= pos72 < Zlength plain ->
  0 <= pos73 < Zlength plain -> 0 <= pos74 < Zlength plain ->
  0 <= pos75 < Zlength plain -> 0 <= pos76 < Zlength plain ->
  0 <= pos77 < Zlength plain -> 0 <= pos78 < Zlength plain ->
  0 <= pos79 < Zlength plain -> 0 <= pos80 < Zlength plain ->
  0 <= pos81 < Zlength plain -> 0 <= pos82 < Zlength plain ->
  0 <= pos83 < Zlength plain -> 0 <= pos84 < Zlength plain ->
  0 <= pos85 < Zlength plain -> 0 <= pos86 < Zlength plain ->
  0 <= pos87 < Zlength plain -> 0 <= pos88 < Zlength plain ->
  0 <= pos89 < Zlength plain -> 0 <= pos90 < Zlength plain ->
  65 <= letter <= 90 ->
  0 <= p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
    pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
    pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter < Zlength plain.
Proof.
  intros pos65 pos66 pos67 pos68 pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76
    pos77 pos78 pos79 pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88
    pos89 pos90 plain letter
    H65 H66 H67 H68 H69 H70 H71 H72 H73 H74 H75 H76 H77 H78 H79 H80 H81 H82
    H83 H84 H85 H86 H87 H88 H89 H90 Hletter.
  unfold p1071_plain_representative.
  destruct (Z.eq_dec letter 65) as [Heq65 | Hne65]; [subst; exact H65 |].
  destruct (Z.eq_dec letter 66) as [Heq66 | Hne66]; [subst; exact H66 |].
  destruct (Z.eq_dec letter 67) as [Heq67 | Hne67]; [subst; exact H67 |].
  destruct (Z.eq_dec letter 68) as [Heq68 | Hne68]; [subst; exact H68 |].
  destruct (Z.eq_dec letter 69) as [Heq69 | Hne69]; [subst; exact H69 |].
  destruct (Z.eq_dec letter 70) as [Heq70 | Hne70]; [subst; exact H70 |].
  destruct (Z.eq_dec letter 71) as [Heq71 | Hne71]; [subst; exact H71 |].
  destruct (Z.eq_dec letter 72) as [Heq72 | Hne72]; [subst; exact H72 |].
  destruct (Z.eq_dec letter 73) as [Heq73 | Hne73]; [subst; exact H73 |].
  destruct (Z.eq_dec letter 74) as [Heq74 | Hne74]; [subst; exact H74 |].
  destruct (Z.eq_dec letter 75) as [Heq75 | Hne75]; [subst; exact H75 |].
  destruct (Z.eq_dec letter 76) as [Heq76 | Hne76]; [subst; exact H76 |].
  destruct (Z.eq_dec letter 77) as [Heq77 | Hne77]; [subst; exact H77 |].
  destruct (Z.eq_dec letter 78) as [Heq78 | Hne78]; [subst; exact H78 |].
  destruct (Z.eq_dec letter 79) as [Heq79 | Hne79]; [subst; exact H79 |].
  destruct (Z.eq_dec letter 80) as [Heq80 | Hne80]; [subst; exact H80 |].
  destruct (Z.eq_dec letter 81) as [Heq81 | Hne81]; [subst; exact H81 |].
  destruct (Z.eq_dec letter 82) as [Heq82 | Hne82]; [subst; exact H82 |].
  destruct (Z.eq_dec letter 83) as [Heq83 | Hne83]; [subst; exact H83 |].
  destruct (Z.eq_dec letter 84) as [Heq84 | Hne84]; [subst; exact H84 |].
  destruct (Z.eq_dec letter 85) as [Heq85 | Hne85]; [subst; exact H85 |].
  destruct (Z.eq_dec letter 86) as [Heq86 | Hne86]; [subst; exact H86 |].
  destruct (Z.eq_dec letter 87) as [Heq87 | Hne87]; [subst; exact H87 |].
  destruct (Z.eq_dec letter 88) as [Heq88 | Hne88]; [subst; exact H88 |].
  destruct (Z.eq_dec letter 89) as [Heq89 | Hne89]; [subst; exact H89 |].
  destruct (Z.eq_dec letter 90) as [Heq90 | Hne90]; [subst; exact H90 |].
  lia.
Qed.

Lemma CoveredPrefix_transfer : forall (cipher plain : list Z),
  Zlength cipher = Zlength plain ->
  ConsistentPrefix cipher plain (Zlength cipher) ->
  Uppercase cipher ->
  CoveredPrefix plain 91 ->
  CoveredPrefix cipher 91.
Proof.
  intros cipher plain Hlength Hconsistent HupperCipher HcoveredPlain.
  assert (forall left right,
      0 <= left < Zlength cipher -> 0 <= right < Zlength cipher ->
      Znth left cipher 0 = Znth right cipher 0 <->
      Znth left plain 0 = Znth right plain 0) as HpairAll.
  { intros left right Hleft Hright.
    assert (left < right \/ right < left \/ left = right) as
      [Hlt | [Hgt | Hequal]] by lia.
    - apply PairAgrees_sym.
      unfold ConsistentPrefix in Hconsistent.
      apply Hconsistent; lia.
    - unfold ConsistentPrefix in Hconsistent.
      apply Hconsistent; lia.
    - subst right.
      split; intros _; reflexivity.
  }
  assert (forall left right,
      0 <= left < Zlength cipher -> 0 <= right < Zlength cipher ->
      Znth left cipher 0 = Znth right cipher 0 ->
      Znth left plain 0 = Znth right plain 0) as HsameCipherPlain by
    (intros left right Hleft Hright Hsame;
     exact ((proj1 (HpairAll left right Hleft Hright)) Hsame)).
  unfold CoveredPrefix in *.
  destruct (HcoveredPlain 65 ltac:(lia)) as [pos65 [Hpos65 Hplain65]].
  destruct (HcoveredPlain 66 ltac:(lia)) as [pos66 [Hpos66 Hplain66]].
  destruct (HcoveredPlain 67 ltac:(lia)) as [pos67 [Hpos67 Hplain67]].
  destruct (HcoveredPlain 68 ltac:(lia)) as [pos68 [Hpos68 Hplain68]].
  destruct (HcoveredPlain 69 ltac:(lia)) as [pos69 [Hpos69 Hplain69]].
  destruct (HcoveredPlain 70 ltac:(lia)) as [pos70 [Hpos70 Hplain70]].
  destruct (HcoveredPlain 71 ltac:(lia)) as [pos71 [Hpos71 Hplain71]].
  destruct (HcoveredPlain 72 ltac:(lia)) as [pos72 [Hpos72 Hplain72]].
  destruct (HcoveredPlain 73 ltac:(lia)) as [pos73 [Hpos73 Hplain73]].
  destruct (HcoveredPlain 74 ltac:(lia)) as [pos74 [Hpos74 Hplain74]].
  destruct (HcoveredPlain 75 ltac:(lia)) as [pos75 [Hpos75 Hplain75]].
  destruct (HcoveredPlain 76 ltac:(lia)) as [pos76 [Hpos76 Hplain76]].
  destruct (HcoveredPlain 77 ltac:(lia)) as [pos77 [Hpos77 Hplain77]].
  destruct (HcoveredPlain 78 ltac:(lia)) as [pos78 [Hpos78 Hplain78]].
  destruct (HcoveredPlain 79 ltac:(lia)) as [pos79 [Hpos79 Hplain79]].
  destruct (HcoveredPlain 80 ltac:(lia)) as [pos80 [Hpos80 Hplain80]].
  destruct (HcoveredPlain 81 ltac:(lia)) as [pos81 [Hpos81 Hplain81]].
  destruct (HcoveredPlain 82 ltac:(lia)) as [pos82 [Hpos82 Hplain82]].
  destruct (HcoveredPlain 83 ltac:(lia)) as [pos83 [Hpos83 Hplain83]].
  destruct (HcoveredPlain 84 ltac:(lia)) as [pos84 [Hpos84 Hplain84]].
  destruct (HcoveredPlain 85 ltac:(lia)) as [pos85 [Hpos85 Hplain85]].
  destruct (HcoveredPlain 86 ltac:(lia)) as [pos86 [Hpos86 Hplain86]].
  destruct (HcoveredPlain 87 ltac:(lia)) as [pos87 [Hpos87 Hplain87]].
  destruct (HcoveredPlain 88 ltac:(lia)) as [pos88 [Hpos88 Hplain88]].
  destruct (HcoveredPlain 89 ltac:(lia)) as [pos89 [Hpos89 Hplain89]].
  destruct (HcoveredPlain 90 ltac:(lia)) as [pos90 [Hpos90 Hplain90]].
  intro query.
  intro Hquery.
  destruct (classic
    (exists index, 0 <= index < Zlength cipher /\ Znth index cipher 0 = query)) as [Hfound | Hmissing].
  - exact Hfound.
  - exfalso.
    assert (forall letter, 65 <= letter <= 90 ->
      0 <= p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter < Zlength plain) as HrepresentativePlain by
      (intros letter Hletter; apply p1071_representative_range; assumption).
    assert (forall letter, 65 <= letter <= 90 ->
      0 <= p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter < Zlength cipher) as HrepresentativeCipher by
      (intros letter Hletter;
       pose proof (HrepresentativePlain letter Hletter) as HplainIndex; lia).
    assert (forall letter, 65 <= letter <= 90 ->
      Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) plain 0 = letter) as HrepresentativeValue by
      (intros letter Hletter; apply p1071_representative_value; assumption).
    assert (NoDup (map (fun letter : Z =>
      Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) cipher 0) p1071_alphabet)) as HmappedNoDup.
    { apply p1071_NoDup_map_injective.
      - exact p1071_alphabet_NoDup.
      - intros leftLetter rightLetter HleftIn HrightIn HcipherEqual.
        assert (65 <= leftLetter <= 90) as HleftLetter.
        { p1071_alphabet_membership HleftIn. }
        assert (65 <= rightLetter <= 90) as HrightLetter.
        { p1071_alphabet_membership HrightIn. }
        assert (Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69
          pos70 pos71 pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80
          pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88 pos89 pos90 leftLetter)
          plain 0 =
          Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69
          pos70 pos71 pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80
          pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88 pos89 pos90 rightLetter)
          plain 0) as HplainEqual by
          (apply HsameCipherPlain;
           [ apply HrepresentativeCipher; exact HleftLetter
           | apply HrepresentativeCipher; exact HrightLetter
           | exact HcipherEqual ]).
        rewrite (HrepresentativeValue leftLetter HleftLetter) in HplainEqual.
        rewrite (HrepresentativeValue rightLetter HrightLetter) in HplainEqual.
        lia. }
    assert (~ In query (map (fun letter : Z =>
      Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) cipher 0) p1071_alphabet)) as HqueryAbsent.
    { intro Hin; apply Hmissing.
      apply in_map_iff in Hin.
      destruct Hin as [letter [HcipherValue HletterIn]].
      assert (65 <= letter <= 90) as Hletter.
      { p1071_alphabet_membership HletterIn. }
      exists (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter).
      split; [apply HrepresentativeCipher; exact Hletter | exact HcipherValue]. }
    assert (NoDup (query :: map (fun letter : Z =>
      Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) cipher 0) p1071_alphabet)) as HwithQueryNoDup by
      (constructor; [exact HqueryAbsent | exact HmappedNoDup]).
    assert (incl (query :: map (fun letter : Z =>
      Znth (p1071_plain_representative pos65 pos66 pos67 pos68 pos69 pos70 pos71
        pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79 pos80 pos81 pos82 pos83
        pos84 pos85 pos86 pos87 pos88 pos89 pos90 letter) cipher 0) p1071_alphabet) p1071_alphabet) as HinsideAlphabet.
    { intro value.
      intro Hin.
      destruct Hin as [HvalueEqual | HmappedIn].
      - subst value; unfold p1071_alphabet; simpl; lia.
      - apply in_map_iff in HmappedIn.
        destruct HmappedIn as [letter [HvalueEqual HletterIn]].
        subst value.
        assert (65 <= letter <= 90) as Hletter.
        { p1071_alphabet_membership HletterIn. }
        assert (65 <= Znth (p1071_plain_representative pos65 pos66 pos67 pos68
          pos69 pos70 pos71 pos72 pos73 pos74 pos75 pos76 pos77 pos78 pos79
          pos80 pos81 pos82 pos83 pos84 pos85 pos86 pos87 pos88 pos89 pos90
          letter) cipher 0 <= 90) as HvalueRange by
          (apply HupperCipher; apply HrepresentativeCipher; exact Hletter).
        unfold p1071_alphabet; simpl; lia. }
    pose proof (NoDup_incl_length HwithQueryNoDup HinsideAlphabet) as HbadLength.
    unfold p1071_alphabet in HbadLength.
    simpl in HbadLength.
    lia.
Qed.

Lemma CandidatePrefix_complete : forall (cipher plain : list Z) (letter bound candidate : Z),
  CandidatePrefix cipher plain letter bound candidate ->
  ConsistentPrefix cipher plain bound ->
  bound = Zlength cipher -> Zlength cipher = Zlength plain ->
  Uppercase cipher -> CoveredPrefix plain 91 ->
  65 <= letter <= 90 ->
  exists index, 0 <= index < Zlength cipher /\
    Znth index cipher 0 = letter /\ Znth index plain 0 = candidate.
Proof.
  intros cipher plain letter bound candidate Hcandidate Hconsistent Hbound Hlength HupperCipher HcoveredPlain Hletter.
  unfold CandidatePrefix in Hcandidate.
  destruct Hcandidate as [HcandidateRange [Hmapping HseenOrStart]].
  destruct HseenOrStart as [Hseen | Hstart].
  - destruct Hseen as [index [Hrange Hcipher]].
    exists index; split; [lia |].
    split; [exact Hcipher | apply Hmapping; lia].
  - assert (65 <= letter < 91) as HletterOpen by lia.
    destruct (CoveredPrefix_transfer cipher plain Hlength
        (ConsistentPrefix_count_eq _ _ bound (Zlength cipher) Hconsistent Hbound)
        HupperCipher HcoveredPlain letter HletterOpen) as [index [Hrange Hcipher]].
    exists index; split; [exact Hrange |].
    split; [exact Hcipher | apply Hmapping; lia].
Qed.

Lemma DecodedPrefix_succ : forall (cipher plain message output : list Z)
  (count candidate index : Z),
  DecodedPrefix cipher plain message output count ->
  0 <= index < Zlength cipher ->
  Znth index cipher 0 = Znth count message 0 ->
  Znth index plain 0 = candidate ->
  0 <= count -> count < Zlength output ->
  DecodedPrefix cipher plain message (replace_Znth count candidate output) (count + 1).
Proof.
  intros cipher plain message output count candidate index Hprefix Hindex Hcipher Hcandidate HcountNonneg HcountBelow.
  unfold DecodedPrefix in *.
  intros position Hrange.
  assert (position < count \/ position = count) as [Hsmaller | Hequal] by lia.
  - destruct (Hprefix position ltac:(lia)) as [oldIndex [HrangeOld [HcipherOld HoutputOld]]].
    exists oldIndex; split; [exact HrangeOld |].
    split; [exact HcipherOld |].
    assert (0 <= count < Zlength output) as HcountRange by lia.
    assert (0 <= position < Zlength output) as HpositionRange by lia.
    rewrite Znth_replace_Znth_Diff with (d := 0) (l := output) (i := count) by lia.
    exact HoutputOld.
  - subst position.
    exists index; split; [exact Hindex |].
    split; [exact Hcipher |].
    assert (0 <= count < Zlength output) as HcountRange by lia.
    rewrite Znth_replace_Znth_Same with (d := 0) (l := output) (i := count) by lia.
    symmetry; exact Hcandidate.
Qed.

Lemma p1071_Zlength_replace_Znth : forall (contents : list Z) (position value : Z),
  Zlength (replace_Znth position value contents) = Zlength contents.
Proof.
  intros contents position value.
  apply Zlength_replace_Znth.
Qed.

Lemma ValidTraining_bad_plain : forall (cipher plain : list Z) (leftpos rightpos : Z),
  rightpos < leftpos -> 0 <= leftpos -> 0 <= rightpos ->
  leftpos < Zlength cipher ->
  Znth leftpos plain 0 = Znth rightpos plain 0 ->
  Znth leftpos cipher 0 <> Znth rightpos cipher 0 ->
  ~ ValidTraining cipher plain.
Proof.
  intros cipher plain leftpos rightpos Hordered Hleft Hright Hlength Hplain Hcipher Hvalid.
  unfold ValidTraining, ConsistentPrefix in Hvalid.
  destruct Hvalid as [Hconsistent Hcovered].
  assert (PairAgrees cipher plain leftpos rightpos) as Hpair.
  { apply Hconsistent; lia. }
  unfold PairAgrees in Hpair.
  exact (Hcipher ((proj2 Hpair) Hplain)).
Qed.

Lemma ValidTraining_bad_cipher : forall (cipher plain : list Z) (leftpos rightpos : Z),
  rightpos < leftpos -> 0 <= leftpos -> 0 <= rightpos ->
  leftpos < Zlength cipher ->
  Znth leftpos plain 0 <> Znth rightpos plain 0 ->
  Znth leftpos cipher 0 = Znth rightpos cipher 0 ->
  ~ ValidTraining cipher plain.
Proof.
  intros cipher plain leftpos rightpos Hordered Hleft Hright Hlength Hplain Hcipher Hvalid.
  unfold ValidTraining, ConsistentPrefix in Hvalid.
  destruct Hvalid as [Hconsistent Hcovered].
  assert (PairAgrees cipher plain leftpos rightpos) as Hpair.
  { apply Hconsistent; lia. }
  unfold PairAgrees in Hpair.
  exact (Hplain ((proj1 Hpair) Hcipher)).
Qed.

Lemma ValidTraining_not_unseen : forall (cipher plain : list Z) (letter bound : Z),
  SeenLetter plain letter bound 0 ->
  bound = Zlength plain ->
  65 <= letter -> letter < 91 ->
  ~ ValidTraining cipher plain.
Proof.
  intros cipher plain letter bound Hseen Hbound Hlow Hhigh Hvalid.
  unfold SeenLetter in Hseen.
  unfold ValidTraining, CoveredPrefix in Hvalid.
  destruct Hseen as [Hbit Hiff].
  destruct Hvalid as [Hconsistent Hcovered].
  destruct (Hcovered letter ltac:(lia)) as [position [Hrange Hvalue]].
  assert (exists position, 0 <= position < bound /\ Znth position plain 0 = letter) as Hexisting.
  { exists position; split; [lia | exact Hvalue]. }
  assert (0 = 1) as Hbad by (apply (proj2 Hiff); exact Hexisting).
  lia.
Qed.
