From Stdlib Require Import ZArith List Permutation.
From AUXLib Require Import ListLib.
From SumLib Require Import ZRange.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(** The four unchanged matrix assumptions, shared by the contract and
    both scan invariants. Array ownership remains an IntArray resource. *)
Definition KingdomsMatrix (a : list Z) (n : Z) : Prop :=
  (forall i, 0 <= i < n*n -> 0 <= Znth i a 0 <= 1000000000) /\
  (forall i, 0 <= i < n -> Znth (i*n+i) a 0 = 0) /\
  (forall i j, 0 <= i < n -> 0 <= j < n ->
    Znth (i*n+j) a 0 = Znth (j*n+i) a 0) /\
  (forall i j p q, 0 <= i < j -> j < n -> 0 <= p < q -> q < n ->
    Znth (i*n+j) a 0 = Znth (p*n+q) a 0 -> i=p /\ j=q).

(** Signature: three_kingdoms(strength,n) returns an integer.
    Preconditions: even 4<=n<=500; a symmetric, zero-diagonal n*n matrix
    in [0,10^9], with distinct strengths of different unordered pairs.
    Output: the maximum player army strength over all winning legal
    complete alternating drafts against the exact greedy computer.
    In particular, a winning complete draft exists. The matrix is preserved.

    A draft lists all vertices in their actual selection order. Thus the
    suffix starting at 2*r+1 is exactly the free set at computer turn r. *)
Definition KingdomsLegalDraft (a : list Z) (n : Z) (draft : list Z) : Prop :=
  Permutation draft (Zrange 0 n) /\
  forall r, 0 <= r < n / 2 ->
    exists p, 0 <= p <= r /\
    max_value_of_subset Z.le
      (fun ij : Z * Z =>
         0 <= fst ij <= r /\ 2*r+1 <= snd ij < n)
      (fun ij => Znth
         (Znth (2*fst ij) draft 0 * n + Znth (snd ij) draft 0) a 0)
      (Znth (Znth (2*p) draft 0 * n + Znth (2*r+1) draft 0) a 0).

(** side=0 is the player's army, side=1 the computer's army. *)
Definition KingdomsArmyScore (a : list Z) (n : Z)
    (draft : list Z) (side score : Z) : Prop :=
  max_value_of_subset Z.le
    (fun ij : Z * Z => 0 <= fst ij < snd ij /\ snd ij < n / 2)
    (fun ij => Znth
      (Znth (2*fst ij+side) draft 0 * n +
       Znth (2*snd ij+side) draft 0) a 0)
    score.

Definition KingdomsSpec (a : list Z) (n answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun score => exists draft computer_score,
      KingdomsLegalDraft a n draft /\
      KingdomsArmyScore a n draft 0 score /\
      KingdomsArmyScore a n draft 1 computer_score /\
      computer_score < score)
    (fun score => score) answer.

(** Largest and second largest incident strengths in a row prefix.
    Taking minima over two distinct edges characterizes the second largest;
    zero is included to cover empty and singleton prefixes uniformly. *)
Definition KingdomsRowTopTwo (a : list Z) (n row upto largest second : Z)
    : Prop :=
  max_value_of_subset Z.le
    (fun v => v=0 \/ exists c,
      0 <= c < upto /\ c <> row /\ v = Znth (row*n+c) a 0)
    (fun v => v) largest /\
  max_value_of_subset Z.le
    (fun v => v=0 \/ exists c d,
      0 <= c < d /\ d < upto /\ c <> row /\ d <> row /\
      v = Z.min (Znth (row*n+c) a 0) (Znth (row*n+d) a 0))
    (fun v => v) second.

(** Maximum second-largest incident strength at a completed vertex.
    This is progress information, not the top-level game specification. *)
Definition KingdomsRowsBest (a : list Z) (n upto answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun v => v=0 \/ exists row c d,
      0 <= row < upto /\ 0 <= c < d /\ d < n /\
      c <> row /\ d <> row /\
      v = Z.min (Znth (row*n+c) a 0) (Znth (row*n+d) a 0))
    (fun v => v) answer.

From Stdlib Require Import Lia Classical_Prop.
From Stdlib Require Import Lia.
Lemma kingdoms_pair_unique__game_result : forall a n i j p q,
 (forall x y, 0 <= x < n -> 0 <= y < n ->
   Znth (x*n+y) a 0 = Znth (y*n+x) a 0) ->
 (forall x y u v, 0 <= x < y -> y < n -> 0 <= u < v -> v < n ->
   Znth (x*n+y) a 0 = Znth (u*n+v) a 0 -> x=u /\ y=v) ->
 0 <= i < n -> 0 <= j < n -> 0 <= p < n -> 0 <= q < n ->
 i <> j -> p <> q -> Znth (i*n+j) a 0 = Znth (p*n+q) a 0 ->
 (i=p /\ j=q) \/ (i=q /\ j=p).
Proof.
 intros a n i j p q S D Hi Hj Hp Hq Hij Hpq E.
 destruct (Z_lt_ge_dec i j); destruct (Z_lt_ge_dec p q).
 - left. eapply D; eauto; lia.
 - right. assert (i=q /\ j=p) by (eapply D; eauto; try lia; rewrite (S q p) by lia; exact E). tauto.
 - right. assert (j=p /\ i=q) by (eapply D; eauto; try lia; rewrite (S j i) by lia; exact E). tauto.
 - left. assert (j=q /\ i=p) by (eapply D; eauto; try lia; rewrite (S j i), (S q p) by lia; exact E). tauto.
Qed.
Lemma kingdoms_rows_pair_bound__game_result : forall a n M,
 KingdomsRowsBest a n n M ->
 forall r x y, 0 <= r < n -> 0 <= x < n -> 0 <= y < n ->
 x <> r -> y <> r -> x <> y ->
 Z.min (Znth (r*n+x) a 0) (Znth (r*n+y) a 0) <= M.
Proof.
 intros a n M [z [[Hz Hmax] E]] r x y Hr Hx Hy Hxr Hyr Hxy.
 subst z. destruct (Z_lt_ge_dec x y).
 - apply Hmax. right. exists r,x,y. repeat split; auto; lia.
 - rewrite Z.min_comm. apply Hmax. right. exists r,y,x. repeat split; auto; lia.
Qed.
Lemma kingdoms_threshold_structure__game_result : forall a n M,
 4 <= n ->
 (forall x y, 0 <= x < n -> 0 <= y < n -> 0 <= Znth (x*n+y) a 0) ->
 (forall x, 0 <= x < n -> Znth (x*n+x) a 0=0) ->
 (forall x y, 0 <= x < n -> 0 <= y < n ->
   Znth (x*n+y) a 0 = Znth (y*n+x) a 0) ->
 (forall x y u v, 0 <= x < y -> y < n -> 0 <= u < v -> v < n ->
   Znth (x*n+y) a 0 = Znth (u*n+v) a 0 -> x=u /\ y=v) ->
 KingdomsRowsBest a n n M ->
 0 < M /\
 (forall r x y, 0 <= r < n -> 0 <= x < n -> 0 <= y < n ->
   M < Znth (r*n+x) a 0 -> M < Znth (r*n+y) a 0 -> x=y) /\
 exists v u w, 0 <= v < n /\ 0 <= u < n /\ 0 <= w < n /\
 v<>u /\ v<>w /\ u<>w /\ Znth (v*n+w) a 0=M /\
 M < Znth (v*n+u) a 0 /\
 (forall z, 0 <= z < n -> z<>u -> Znth (v*n+z) a 0 < Znth (v*n+u) a 0).
Proof.
 intros a n M Hn N D S U B.
 pose proof (kingdoms_rows_pair_bound__game_result a n M B) as PB.
 assert (NN:0 <= M).
 { destruct B as [z [[Hz Hb] E]]. subst. apply Hb. left. reflexivity. }
 assert (PM:0<M).
 { pose proof (N 0 1 ltac:(lia) ltac:(lia)) as N1.
   pose proof (N 0 2 ltac:(lia) ltac:(lia)) as N2.
   pose proof (N 0 3 ltac:(lia) ltac:(lia)) as N3.
   pose proof (PB 0 1 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B12.
   pose proof (PB 0 1 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B13.
   pose proof (PB 0 2 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as B23.
   assert (E12: Znth (0*n+1) a 0 <> Znth (0*n+2) a 0).
   { intro E. specialize (U 0 1 0 2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E). lia. }
   assert (E13: Znth (0*n+1) a 0 <> Znth (0*n+3) a 0).
   { intro E. specialize (U 0 1 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E). lia. }
   assert (E23: Znth (0*n+2) a 0 <> Znth (0*n+3) a 0).
   { intro E. specialize (U 0 2 0 3 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) E). lia. }
   lia. }
 assert (Match: forall r x y, 0 <= r < n -> 0 <= x < n -> 0 <= y < n ->
   M < Znth (r*n+x) a 0 -> M < Znth (r*n+y) a 0 -> x=y).
 { intros r x y Hr Hx Hy Ex Ey.
   destruct (Z.eq_dec x y); auto.
   assert (x<>r) by (intro; subst x; rewrite D in Ex by lia; lia).
   assert (y<>r) by (intro; subst y; rewrite D in Ey by lia; lia).
   specialize (PB r x y Hr Hx Hy H H0 n0). lia. }
 split; [exact PM|]. split; [exact Match|].
 destruct B as [b [[Hb Hmax] Eb]]. subst b.
 destruct Hb as [E|[v [c [d [Hv [Hcd [Hdn [Hcv [Hdv EM]]]]]]]]]; [lia|].
 assert (Hc:0<=c<n) by lia. assert (Hd:0<=d<n) by lia.
 assert (NE: Znth (v*n+c) a 0 <> Znth (v*n+d) a 0).
 { intro E. pose proof (kingdoms_pair_unique__game_result a n v c v d S U Hv Hc Hv Hd ltac:(lia) ltac:(lia) E). lia. }
 destruct (Z_le_gt_dec (Znth (v*n+c) a 0) (Znth (v*n+d) a 0)) as [LE|GT].
 - rewrite Z.min_l in EM by lia. exists v,d,c. repeat split; try lia.
   intros z Hz Hzd. destruct (Z.eq_dec z v); [subst z; rewrite D by lia; pose proof (N v d Hv Hd); lia|].
   assert (HE:Znth (v*n+z) a 0 <> Znth (v*n+d) a 0).
   { intro E. pose proof (kingdoms_pair_unique__game_result a n v z v d S U Hv Hz Hv Hd ltac:(lia) ltac:(lia) E). lia. }
   destruct (Z_le_gt_dec (Znth (v*n+z) a 0) M); [lia|].
   specialize (Match v z d Hv Hz Hd ltac:(lia) ltac:(lia)). contradiction.
 - rewrite Z.min_r in EM by lia. exists v,c,d. repeat split; try lia.
   intros z Hz Hzc. destruct (Z.eq_dec z v); [subst z; rewrite D by lia; pose proof (N v c Hv Hc); lia|].
   assert (HE:Znth (v*n+z) a 0 <> Znth (v*n+c) a 0).
   { intro E. pose proof (kingdoms_pair_unique__game_result a n v z v c S U Hv Hz Hv Hc ltac:(lia) ltac:(lia) E). lia. }
   destruct (Z_le_gt_dec (Znth (v*n+z) a 0) M); [lia|].
   specialize (Match v z c Hv Hz Hc ltac:(lia) ltac:(lia)). contradiction.
Qed.
Lemma kingdoms_range_length__game_result : forall n, 0<=n -> Zlength (Zrange 0 n)=n.
Proof.
 intros n Hn. unfold Zrange.
 assert (H:forall k low, Zlength (Zrange_aux low k)=Z.of_nat k).
 { induction k; intros; simpl; rewrite ?Zlength_nil, ?Zlength_cons, ?IHk; lia. }
 rewrite H. lia.
Qed.
Lemma kingdoms_nodup_index__game_result : forall (l:list Z) i j,
 NoDup l -> 0<=i<Zlength l -> 0<=j<Zlength l ->
 Znth i l 0 = Znth j l 0 -> i=j.
Proof.
 induction l as [|x l IH]; intros i j ND Hi Hj E.
 - rewrite Zlength_nil in *. lia.
 - inversion ND as [|? ? NI NT]; subst.
   rewrite Zlength_cons in Hi,Hj.
   destruct (Z.eq_dec i 0); destruct (Z.eq_dec j 0); subst; auto.
   + rewrite Znth0_cons, Znth_cons in E by lia.
     exfalso. apply NI. rewrite E. apply Znth_In_Zlength. lia.
   + rewrite Znth0_cons, Znth_cons in E by lia.
     exfalso. apply NI. rewrite <- E. apply Znth_In_Zlength. lia.
   + rewrite !Znth_cons in E by lia.
     assert (i-1=j-1) by (eapply IH; eauto; lia). lia.
Qed.
Lemma kingdoms_draft_indices__game_result : forall n draft,
 0<=n -> Permutation draft (Zrange 0 n) ->
 Zlength draft=n /\
 (forall i, 0<=i<n -> 0<=Znth i draft 0<n) /\
 (forall i j, 0<=i<n -> 0<=j<n -> Znth i draft 0=Znth j draft 0 -> i=j).
Proof.
 intros n draft Hn HP.
 assert (L:Zlength draft=n).
 { assert (E:Zlength draft=Zlength (Zrange 0 n)).
   { induction HP; rewrite ?Zlength_nil, ?Zlength_cons in *; lia. }
   rewrite E. apply kingdoms_range_length__game_result; auto. }
 split; [exact L|]. split.
 - intros i Hi. apply (proj2 (In_Zrange 0 n _)).
   eapply Permutation_in; [exact HP|]. apply Znth_In_Zlength. lia.
 - intros i j Hi Hj E. eapply kingdoms_nodup_index__game_result; eauto; try lia.
   eapply Permutation_NoDup; [apply Permutation_sym; exact HP|]. apply NoDup_Zrange.
Qed.
Lemma kingdoms_legal_player_upper__game_result : forall a n M draft,
 0<=n ->
 (forall r x y, 0<=r<n -> 0<=x<n -> 0<=y<n ->
  M<Znth (r*n+x) a 0 -> M<Znth (r*n+y) a 0 -> x=y) ->
 KingdomsLegalDraft a n draft ->
 (forall i j, 0<=i<j -> j<n/2 ->
  Znth (Znth (2*i) draft 0*n+Znth (2*j) draft 0) a 0<=M) /\
 (forall score, KingdomsArmyScore a n draft 0 score -> score<=M).
Proof.
 intros a n M draft Hn HM [HP HG].
 destruct (kingdoms_draft_indices__game_result n draft Hn HP) as [L [R I]].
 pose proof (Z.div_mod n 2 ltac:(lia)) as HD.
 pose proof (Z.mod_pos_bound n 2 ltac:(lia)) as HR.
 assert (Step:forall r, 0<=r<n/2 -> forall p j,
   0<=p<=r -> 2*r+2<=j<n ->
   Znth (Znth (2*p) draft 0*n+Znth j draft 0) a 0<=M).
 { intros r Hr. remember (Z.to_nat r) as k eqn:Ek. revert r Hr Ek.
   induction k as [k IH] using lt_wf_ind; intros r Hr Ek p j Hp Hj.
   assert (ER: r=Z.of_nat (Z.to_nat r)) by lia.
   destruct (Z_lt_ge_dec p r) as [Pr|Pr].
   - assert (0<=r-1<n/2) as Hr1 by lia.
     eapply (IH (Z.to_nat (r-1)) ltac:(lia) (r-1) Hr1); try lia.
   - assert (p=r) by lia. subst p.
     destruct (Z_le_gt_dec (Znth (Znth (2*r) draft 0*n+Znth j draft 0) a 0) M); auto.
     destruct (HG r Hr) as [q [Hq [b [[[Hbi Hbj] Hmax] EQ]]]].
     pose proof (Hmax (r,j) ltac:(change (0<=r<=r /\ 2*r+1<=j<n); lia)) as Emax.
     rewrite EQ in Emax. cbn [fst snd] in Emax.
     assert (Q:q=r).
     { destruct (Z.eq_dec q r); auto.
       assert (0<=r-1<n/2) as Hr1 by lia.
       pose proof (IH (Z.to_nat (r-1)) ltac:(lia) (r-1) Hr1 ltac:(lia) q (2*r+1) ltac:(lia) ltac:(lia)) as Eold.
       lia. }
     subst q.
     assert (V:Znth (2*r+1) draft 0=Znth j draft 0).
     { eapply (HM (Znth (2*r) draft 0) (Znth (2*r+1) draft 0) (Znth j draft 0)); [apply R; lia|apply R; lia|apply R; lia|lia|lia]. }
     specialize (I (2*r+1) j ltac:(lia) ltac:(lia) V). lia.
 }
 assert (Bound:forall i j,0<=i<j -> j<n/2 ->
   Znth (Znth (2*i) draft 0*n+Znth (2*j) draft 0) a 0<=M).
 { intros i j Hij Hj. apply (Step i); lia. }
 split; [exact Bound|]. intros score [ij [[Hij Hmax] E]].
 destruct ij as [i j]. cbn [fst snd] in *. subst score. rewrite !Z.add_0_r.
 destruct Hij as [Hij Hj]. apply Bound; auto.
Qed.
Lemma kingdoms_finite_max__game_result : forall (A:Type) (f:A->Z) L,
 L<>[] -> exists x, In x L /\ forall y,In y L -> f y<=f x.
Proof.
 intros A f L. induction L as [|a L IH]; intro NE; [contradiction|].
 destruct L as [|b L].
 - exists a. simpl. split; auto. intros y [E|[]]. subst; lia.
 - destruct (IH ltac:(discriminate)) as [x [Hx HM]].
   destruct (Z_le_gt_dec (f a) (f x)).
   + exists x. split; [right; exact Hx|]. intros y [E|Hy]; subst; auto.
   + exists a. split; [left; reflexivity|]. intros y [E|Hy]; subst; try lia.
     specialize (HM y Hy). lia.
Qed.
Lemma kingdoms_extract__game_result : forall (L:list Z) x,
 NoDup L -> In x L -> exists R, Permutation L (x::R) /\ NoDup R /\ ~In x R.
Proof.
 intros L x ND HX. apply in_split in HX. destruct HX as [L1 [L2 E]]. subst L.
 exists (L1++L2). assert (HP:Permutation (L1++x::L2) (x::L1++L2)).
 { apply Permutation_sym. apply Permutation_middle. }
 split; [exact HP|]. apply (Permutation_NoDup HP) in ND. inversion ND; auto.
Qed.
Lemma kingdoms_pair_max__game_result : forall (E:Z->Z->Z) P F,
 P<>[] -> F<>[] -> exists p y, In p P /\ In y F /\
 forall p' z, In p' P -> In z F -> E p' z<=E p y.
Proof.
 intros E P F PN FN.
 assert (NE:list_prod P F<>[]).
 { destruct P; destruct F; simpl; try contradiction; discriminate. }
 destruct (kingdoms_finite_max__game_result (Z*Z)%type (fun xy=>E (fst xy) (snd xy)) (list_prod P F) NE)
 as [[p y] [IN HM]]. apply in_prod_iff in IN. destruct IN as [IP IY].
 exists p,y. repeat split; auto. intros p' z PP FF. apply (HM (p',z)). apply in_prod_iff; auto.
Qed.
Lemma kingdoms_alternating_completion__game_result : forall (E:Z->Z->Z) M U,
 (forall x y,In x U ->In y U ->E x y=E y x) ->
 (forall r x y,In r U ->In x U ->In y U ->M<E r x ->M<E r y ->x=y) ->
 (forall x,In x U ->E x x<M) ->
 forall m P C F,
 P<>[] -> NoDup F -> length F=(2*m)%nat ->
 (forall x,In x (P++C++F) ->In x U) ->
 (forall x y,In x (C++F) ->In y (C++F) ->E x y<>M) ->
 (forall x y,In x C ->In y C ->E x y<M) ->
 (forall c d x y,In c C ->In d C ->In x F ->In y F ->
   M<E c x ->M<E d y ->x=y) ->
 exists T:list (Z*Z),
 Permutation (flat_map (fun xy=>[fst xy;snd xy]) T) F /\
 (forall L x y R,T=L++(x,y)::R ->
  exists p,In p (P++map fst L++[x]) /\
  forall p' z,In p' (P++map fst L++[x]) ->
  In z (y::flat_map (fun xy=>[fst xy;snd xy]) R) -> E p' z<=E p y) /\
 (forall c d,In c (C++map snd T) ->In d (C++map snd T) ->E c d<M).
Proof.
 intros E M U SY MT DI m. induction m as [|m IH]; intros P C F PN ND LF IU NM CC RF.
 - destruct F; [|discriminate]. exists []. simpl. split; [constructor|]. split.
   + intros L x y R EQ. destruct L; discriminate.
   + intros c d HC HD. rewrite !app_nil_r in *. auto.
 - assert (FNE:F<>[]) by (intro; subst; discriminate).
   assert (Choice:exists x,In x F /\ forall c z,In c C ->In z F ->z<>x ->E c z<=M).
   { destruct (classic (exists c z,In c C /\ In z F /\ M<E c z)) as [[c [z [HC [HZ HE]]]]|NO].
     - exists z. split; auto. intros d y HD HY YZ.
       destruct (Z_le_gt_dec (E d y) M) as [LE|GT]; auto. exfalso. apply YZ.
       exact (RF d c y z HD HC HY HZ ltac:(lia) HE).
     - destruct F as [|x F]; [contradiction|]. exists x. split; [left; auto|].
       intros c z HC HZ NE. destruct (Z_le_gt_dec (E c z) M); auto.
       exfalso. apply NO. exists c,z; repeat split; auto; lia. }
   destruct Choice as [x [XF HX]].
   destruct (kingdoms_extract__game_result F x ND XF) as [F1 [PF1 [ND1 XN]]].
   assert (L1:length F1=S (2*m)%nat).
   { pose proof (Permutation_length PF1). simpl in H. lia. }
   assert (F1NE:F1<>[]) by (intro; subst; discriminate).
   assert (P1NE:P++[x]<>[]) by (intro HH; apply app_eq_nil in HH; destruct HH; discriminate).
   destruct (kingdoms_pair_max__game_result E (P++[x]) F1 P1NE F1NE)
     as [p [y [PP [YF HM]]]].
   destruct (kingdoms_extract__game_result F1 y ND1 YF) as [F2 [PF2 [ND2 YN]]].
   assert (LF2:length F2=(2*m)%nat).
   { pose proof (Permutation_length PF2). simpl in H. lia. }
   assert (F1F:forall z,In z F1 ->In z F).
   { intros z HZ. eapply Permutation_in; [apply Permutation_sym; exact PF1|]. right; auto. }
   assert (F2F1:forall z,In z F2 ->In z F1).
   { intros z HZ. eapply Permutation_in; [apply Permutation_sym; exact PF2|]. right; auto. }
   assert (FY:In y F) by auto.
   assert (CX:forall c z,In c C ->In z F1 ->E c z<=M).
   { intros c z HC HZ. apply HX; auto. intro EQ; subst z; contradiction. }
   assert (CY:forall c,In c C ->E c y<M).
   { intros c HC. pose proof (CX c y HC YF).
     assert (E c y<>M) by (apply NM; apply in_or_app; auto). lia. }
   assert (IY:In y U) by (apply IU; repeat rewrite in_app_iff; auto).
   assert (CC1:forall c d,In c (C++[y]) ->In d (C++[y]) ->E c d<M).
   { intros c d HC HD. apply in_app_iff in HC,HD.
     destruct HC as [HC|[HC|[]]]; destruct HD as [HD|[HD|[]]]; subst; auto.
     rewrite SY; [auto|exact IY|]. apply IU. apply in_or_app. right. apply in_or_app. auto. }
   assert (IU1:forall z,In z ((P++[x])++(C++[y])++F2) ->In z U).
   { intros z HZ. repeat rewrite in_app_iff in HZ. simpl in HZ.
     apply IU. repeat rewrite in_app_iff. destruct HZ as [[HP|[HX0|[]]]|[[HC|[HY0|[]]]|HF]]; subst; auto. }
   assert (NM1:forall c d,In c ((C++[y])++F2) ->In d ((C++[y])++F2) ->E c d<>M).
   { intros c d HC HD. apply NM; repeat rewrite in_app_iff in *; simpl in *;
     intuition subst; auto. }
   assert (RF1:forall c d z t,In c (C++[y]) ->In d (C++[y]) ->In z F2 ->In t F2 ->
     M<E c z ->M<E d t ->z=t).
   { intros c d z t HC HD HZ HT EZ ET.
     apply in_app_iff in HC,HD. destruct HC as [HC|[HC|[]]]; destruct HD as [HD|[HD|[]]]; subst.
     - pose proof (CX c z HC (F2F1 z HZ)). lia.
     - pose proof (CX c z HC (F2F1 z HZ)). lia.
     - pose proof (CX d t HD (F2F1 t HT)). lia.
     - eapply MT; eauto; apply IU; repeat rewrite in_app_iff; auto. }
   destruct (IH (P++[x]) (C++[y]) F2 P1NE ND2 LF2 IU1 NM1 CC1 RF1)
     as [T [PT [GT CT]]].
   exists ((x,y)::T). split.
   + cbn [flat_map fst snd]. eapply Permutation_trans; [apply perm_skip; apply perm_skip; exact PT|].
     eapply Permutation_trans; [apply perm_skip; apply Permutation_sym; exact PF2|].
     apply Permutation_sym; exact PF1.
   + split.
     * intros L x0 y0 R EQ. destruct L as [|[l1 l2] L].
       -- inversion EQ; subst x0 y0 R. exists p.
          cbn [map]. rewrite app_nil_l. split; auto.
          intros p' z HP HZ. apply HM; auto.
          destruct HZ as [HZ|HZ]; [subst; auto|]. apply F2F1.
          eapply Permutation_in; [exact PT|exact HZ].
       -- inversion EQ; subst l1 l2. specialize (GT L x0 y0 R H2).
          destruct GT as [p0 [HP0 HG0]]. exists p0.
          cbn [map fst]. rewrite <- app_assoc in HP0.
          cbn [app] in HP0. split; [exact HP0|].
          intros p' z HP HZ. apply HG0; auto.
          rewrite <- app_assoc. exact HP.
     * cbn [map snd]. intros c d HC HD. apply CT; rewrite <- app_assoc; exact HC || exact HD.
Qed.
Lemma kingdoms_opening_completion__game_result : forall (E:Z->Z->Z) M U k v u w,
 NoDup U -> length U=(2*k)%nat -> (2<=k)%nat ->
 In v U ->In u U ->In w U -> v<>u ->v<>w ->u<>w ->
 (forall x y,In x U ->In y U ->E x y=E y x) ->
 (forall r x y,In r U ->In x U ->In y U ->M<E r x ->M<E r y ->x=y) ->
 (forall x,In x U ->E x x<M) ->
 (forall x y,In x U ->In y U ->E x y=M ->x=v \/ x=w) ->
 E v w=M -> M<E v u ->
 (forall z,In z U ->z<>u ->E v z<E v u) ->
 exists y T,
 Permutation (flat_map (fun xy=>[fst xy;snd xy]) ((v,u)::(w,y)::T)) U /\
 (forall L x c R,((v,u)::(w,y)::T)=L++(x,c)::R ->
  exists p,In p (map fst L++[x]) /\
  forall p' z,In p' (map fst L++[x]) ->
  In z (c::flat_map (fun xy=>[fst xy;snd xy]) R) ->E p' z<=E p c) /\
 (forall c d,In c (map snd ((v,u)::(w,y)::T)) ->
  In d (map snd ((v,u)::(w,y)::T)) ->E c d<M).
Proof.
 intros E M U k v u w ND LU K VU UU WU VUneq VWneq UWneq SY MT DI ME VW VUgt VM.
 destruct (kingdoms_extract__game_result U v ND VU) as [Fv [PV [NDv VN]]].
 assert (UF:In u Fv).
 { pose proof (Permutation_in u PV UU). destruct H; auto; congruence. }
 destruct (kingdoms_extract__game_result Fv u NDv UF) as [Fu [PU [NDu UN]]].
 assert (WF:In w Fu).
 { pose proof (Permutation_in w PV WU). destruct H as [H|H]; [congruence|].
   pose proof (Permutation_in w PU H). destruct H0; auto; congruence. }
 destruct (kingdoms_extract__game_result Fu w NDu WF) as [F [PW [NDF WN]]].
 assert (PF:Permutation U (v::u::w::F)).
 { eapply Permutation_trans; [exact PV|]. apply perm_skip.
   eapply Permutation_trans; [exact PU|]. apply perm_skip. exact PW. }
 assert (LF:length F=(2*k-3)%nat) by (pose proof (Permutation_length PF); cbn in H; lia).
 assert (FNE:F<>[]) by (intro; subst; cbn in LF; lia).
 destruct (kingdoms_pair_max__game_result E [v;w] F ltac:(discriminate) FNE)
   as [p [y [PP [YF HM]]]].
 destruct (kingdoms_extract__game_result F y NDF YF) as [F2 [PY [ND2 YN]]].
 assert (PF2:Permutation U (v::u::w::y::F2)).
 { eapply Permutation_trans; [exact PF|]. apply perm_skip. apply perm_skip. apply perm_skip. exact PY. }
 assert (NDall:NoDup (v::u::w::y::F2)) by (eapply Permutation_NoDup; eauto).
 assert (IN:forall z,In z [v;w] \/ In z [u;y] \/ In z F2 ->In z U).
 { intros z HZ. eapply Permutation_in; [apply Permutation_sym; exact PF2|]. cbn in *. tauto. }
 assert (EXV:~In v (u::y::F2)).
 { inversion NDall. intro HZ. apply H1. cbn in *. tauto. }
 assert (EXW:~In w (u::y::F2)).
 { inversion NDall as [|? ? NV NT]. inversion NT as [|? ? NU NT2].
   inversion NT2 as [|? ? NW NT3]. intro HZ. cbn in HZ. destruct HZ as [EQ|HZ]; [congruence|].
   apply NW. exact HZ. }
 assert (NM:forall c d,In c ([u;y]++F2) ->In d ([u;y]++F2) ->E c d<>M).
 { intros c d HC HD EQ. destruct (ME c d (IN c ltac:(cbn in *;tauto)) (IN d ltac:(cbn in *;tauto)) EQ);
   subst c; [apply EXV|apply EXW]; exact HC. }
 assert (Ulow:forall z,In z (w::y::F2) ->E u z<=M).
 { intros z HZ. destruct (Z_le_gt_dec (E u z) M); auto.
   assert (HZU:In z U) by (apply IN; cbn in *;tauto).
   assert (EQ:z=v).
   { eapply (MT u z v UU HZU VU); [lia|]. rewrite SY; auto. }
   subst z. exfalso. apply EXV. cbn in *. intuition congruence. }
 assert (CC:forall c d,In c [u;y] ->In d [u;y] ->E c d<M).
 { intros c d HC HD. cbn in HC,HD. destruct HC as [HC|[HC|[]]]; destruct HD as [HD|[HD|[]]]; subst c d.
   - apply DI; auto.
   - pose proof (Ulow y ltac:(cbn;auto)). assert (E u y<>M) by (apply NM;cbn;auto). lia.
   - rewrite SY; [|apply IN;cbn;tauto|exact UU].
     pose proof (Ulow y ltac:(cbn;auto)). assert (E u y<>M) by (apply NM;cbn;auto). lia.
   - apply DI. apply IN. cbn;tauto. }
 assert (RF:forall c d x z,In c [u;y] ->In d [u;y] ->In x F2 ->In z F2 ->
   M<E c x ->M<E d z ->x=z).
 { intros c d x z HC HD HX HZ EX EZ.
   cbn in HC,HD. destruct HC as [HC|[HC|[]]]; destruct HD as [HD|[HD|[]]]; subst c d.
   - pose proof (Ulow x ltac:(cbn;auto)). lia.
   - pose proof (Ulow x ltac:(cbn;auto)). lia.
   - pose proof (Ulow z ltac:(cbn;auto)). lia.
   - eapply (MT y x z); eauto; apply IN; cbn; tauto. }
 assert (L2:length F2=(2*(k-2))%nat).
 { pose proof (Permutation_length PF2). cbn in H. lia. }
 destruct (kingdoms_alternating_completion__game_result E M U SY MT DI (k-2)%nat [v;w] [u;y] F2
   ltac:(discriminate) ND2 L2 ltac:(intros z HZ;apply IN;repeat rewrite in_app_iff in HZ;tauto) NM CC RF)
   as [T [PT [GT CT]]].
 exists y,T. split.
 - cbn [flat_map fst snd app]. eapply Permutation_trans; [repeat apply perm_skip; exact PT|].
   apply Permutation_sym. exact PF2.
 - split; [|exact CT].
   intros L x c R EQ. destruct L as [|[l1 l2] L].
   + inversion EQ; subst x c R. exists v. cbn [map fst app]. split; [left;reflexivity|].
     intros p' z HP HZ. destruct HP as [HP|[]]. subst p'.
     assert (ZU:In z U).
     { eapply Permutation_in; [apply Permutation_sym; exact PF2|].
       cbn in HZ|-*. destruct HZ as [HZ|[HZ|[HZ|HZ]]]; subst; auto.
       right;right;right;right. eapply Permutation_in; [exact PT|exact HZ]. }
     destruct (Z.eq_dec z u); [subst;lia|]. specialize (VM z ZU n). lia.
   + inversion EQ; subst l1 l2. destruct L as [|[l1 l2] L].
     * inversion H2; subst x c R. exists p. cbn [map fst app]. split; auto.
       intros p' z HP HZ. apply HM; auto. eapply Permutation_in; [apply Permutation_sym;exact PY|].
       destruct HZ as [HZ|HZ]; [left;auto|]. right.
       eapply Permutation_in; [exact PT|exact HZ].
     * inversion H2; subst l1 l2. specialize (GT L x c R H3).
       destruct GT as [p0 [HP HG]]. exists p0. split; [exact HP|exact HG].
Qed.
Lemma kingdoms_flat_length__game_result : forall T:list (Z*Z),
 Zlength (flat_map (fun xy=>[fst xy;snd xy]) T)=2*Zlength T.
Proof.
 induction T as [|[x y] T IH]; cbn [flat_map fst snd app];
 rewrite ?Zlength_nil, ?Zlength_cons in *; lia.
Qed.
Lemma kingdoms_pair_split__game_result : forall (T:list (Z*Z)) r,
 0<=r<Zlength T -> exists L x y R,T=L++(x,y)::R /\ Zlength L=r.
Proof.
 induction T as [|[x y] T IH]; intros r Hr; rewrite ?Zlength_nil, ?Zlength_cons in Hr; [lia|].
 destruct (Z.eq_dec r 0).
 - subst. exists [],x,y,T. split; [reflexivity|apply Zlength_nil].
 - destruct (IH (r-1) ltac:(lia)) as [L [u [v [R [EQ LL]]]]].
   exists ((x,y)::L),u,v,R. split; [cbn;f_equal;exact EQ|rewrite Zlength_cons;lia].
Qed.
Lemma kingdoms_flat_even_in__game_result : forall (T:list (Z*Z)) r,
 0<=r<Zlength T ->
 In (Znth (2*r) (flat_map (fun xy=>[fst xy;snd xy]) T) 0) (map fst T).
Proof.
 induction T as [|[x y] T IH]; intros r Hr; rewrite ?Zlength_nil, ?Zlength_cons in Hr; [lia|].
 cbn [flat_map map fst snd app]. destruct (Z.eq_dec r 0).
 - subst. rewrite Znth0_cons. left;auto.
 - rewrite !Znth_cons by lia. right. replace (2*r-1-1) with (2*(r-1)) by lia. apply IH;lia.
Qed.
Lemma kingdoms_flat_odd_in__game_result : forall (T:list (Z*Z)) r,
 0<=r<Zlength T ->
 In (Znth (2*r+1) (flat_map (fun xy=>[fst xy;snd xy]) T) 0) (map snd T).
Proof.
 induction T as [|[x y] T IH]; intros r Hr; rewrite ?Zlength_nil, ?Zlength_cons in Hr; [lia|].
 cbn [flat_map map fst snd app]. destruct (Z.eq_dec r 0).
 - subst. rewrite Znth_cons by lia. replace (2*0+1-1) with 0 by lia. rewrite Znth0_cons. left;auto.
 - rewrite !Znth_cons by lia. right. replace (2*r+1-1-1) with (2*(r-1)+1) by lia. apply IH;lia.
Qed.
Lemma kingdoms_flat_even_member__game_result : forall (T:list (Z*Z)) p,
 In p (map fst T) ->exists r,0<=r<Zlength T /\
 Znth (2*r) (flat_map (fun xy=>[fst xy;snd xy]) T) 0=p.
Proof.
 induction T as [|[x y] T IH]; intros p HP; [contradiction|].
 cbn [map fst] in HP. destruct HP as [HP|HP].
 - subst p. exists 0. split; [rewrite Zlength_cons;pose proof (Zlength_nonneg T);lia|].
   cbn [flat_map fst snd app]. apply Znth0_cons.
 - destruct (IH p HP) as [r [HR HE]]. exists (r+1). split; [rewrite Zlength_cons;lia|].
   cbn [flat_map fst snd app]. rewrite !Znth_cons by lia.
   replace (2*(r+1)-1-1) with (2*r) by lia. exact HE.
Qed.
Lemma kingdoms_pair_trace_legal__game_result : forall a n (T:list (Z*Z)),
 0<=n ->
 Permutation (flat_map (fun xy=>[fst xy;snd xy]) T) (Zrange 0 n) ->
 (forall L x y R,T=L++(x,y)::R ->
  exists p,In p (map fst L++[x]) /\
  forall p' z,In p' (map fst L++[x]) ->
  In z (y::flat_map (fun xy=>[fst xy;snd xy]) R) ->
  Znth (p'*n+z) a 0<=Znth (p*n+y) a 0) ->
 KingdomsLegalDraft a n (flat_map (fun xy=>[fst xy;snd xy]) T).
Proof.
 intros a n T Hn HP GT. split; auto.
 pose proof (proj1 (kingdoms_draft_indices__game_result n _ Hn HP)) as DL.
 pose proof (kingdoms_flat_length__game_result T) as TL.
 intros r HR.
 assert (RR:0<=r<Zlength T).
 { pose proof (Z.div_mod n 2 ltac:(lia));pose proof (Z.mod_pos_bound n 2 ltac:(lia));lia. }
 destruct (kingdoms_pair_split__game_result T r RR) as [L [x [y [R [EQ LL]]]]].
 destruct (GT L x y R EQ) as [p [PP GM]].
 rewrite EQ, flat_map_app in HP,DL|-*. cbn [flat_map fst snd app] in HP,DL|-*.
 pose proof (kingdoms_flat_length__game_result L) as FL. rewrite LL in FL.
 assert (XE:Znth (2*r) (flat_map (fun xy:Z*Z=>[fst xy;snd xy]) L++x::y::flat_map (fun xy:Z*Z=>[fst xy;snd xy]) R) 0=x).
 { rewrite app_Znth2 by lia. replace (2*r-Zlength (flat_map (fun xy:Z*Z=>[fst xy;snd xy]) L)) with 0 by lia. apply Znth0_cons. }
 assert (YE:Znth (2*r+1) (flat_map (fun xy:Z*Z=>[fst xy;snd xy]) L++x::y::flat_map (fun xy:Z*Z=>[fst xy;snd xy]) R) 0=y).
 { rewrite app_Znth2 by lia. replace (2*r+1-Zlength (flat_map (fun xy:Z*Z=>[fst xy;snd xy]) L)) with 1 by lia.
   rewrite Znth_cons by lia. apply Znth0_cons. }
 assert (PE:exists q,0<=q<=r /\
  Znth (2*q) (flat_map (fun xy:Z*Z=>[fst xy;snd xy]) L++x::y::flat_map (fun xy:Z*Z=>[fst xy;snd xy]) R) 0=p).
 { apply in_app_iff in PP. destruct PP as [PP|[PP|[]]].
   - destruct (kingdoms_flat_even_member__game_result L p PP) as [q [HQ HE]].
     exists q. split; [lia|]. rewrite app_Znth1 by lia. exact HE.
   - exists r. split; [lia|]. congruence. }
 destruct PE as [q [HQ QE]]. exists q. split; auto.
 exists (q,2*r+1). split; [split|reflexivity].
 - change (0<=q<=r /\ 2*r+1<=2*r+1<n). pose proof (Z.div_mod n 2 ltac:(lia));pose proof (Z.mod_pos_bound n 2 ltac:(lia));lia.
 - intros [i j] HIJ. change (0<=i<=r /\ 2*r+1<=j<n) in HIJ.
   cbn [fst snd]. rewrite QE,YE. apply GM.
   + apply in_app_iff. destruct (Z.eq_dec i r).
     * subst. rewrite XE. right. left;auto.
     * left. rewrite app_Znth1 by lia. apply kingdoms_flat_even_in__game_result. lia.
   + rewrite app_Znth2 by lia. rewrite Znth_cons by lia. apply Znth_In_Zlength.
     rewrite Zlength_app, !Zlength_cons in DL. rewrite Zlength_cons. lia.
Qed.
Lemma kingdoms_bounded_max__game_result : forall (A:Type) (D:A->Prop) (f:A->Z) B,
 (exists x,D x) -> (forall x,D x ->0<=f x<=B) ->
 exists score,max_value_of_subset Z.le D f score.
Proof.
 intros A D f B [x HX] HB. pose proof (HB x HX) as BX.
 destruct (max_n_in_range (fun s=>exists x,D x /\ f x=s) B ltac:(lia)
   ltac:(exists (f x);split;auto;exists x;auto)) as [M [HM [[HML HMR] HMAX]]].
 destruct HM as [y [HY EY]]. exists M,y. split; [split;auto|exact EY].
 intros z HZ. rewrite EY. apply HMAX; [apply HB;auto|exists z;auto].
Qed.
Lemma kingdoms_length_cast__game_result : forall (A:Type) (L:list A),
 Z.of_nat (length L)=Zlength L.
Proof. intros A L. induction L;cbn [length];rewrite ?Zlength_nil,?Zlength_cons;lia. Qed.
Lemma kingdoms_army_exists__game_result : forall a n k B draft side,
 4<=n -> n=2*k -> (side=0 \/ side=1) ->
 (forall x y,0<=x<n ->0<=y<n ->0<=Znth (x*n+y) a 0<=B) ->
 Permutation draft (Zrange 0 n) ->exists score,KingdomsArmyScore a n draft side score.
Proof.
 intros a n k B draft side Hn NK HS NB HP.
 destruct (kingdoms_draft_indices__game_result n draft ltac:(lia) HP) as [DL [DR DI]].
 assert (NK2:n/2=k).
 { rewrite NK. replace (2*k) with (k*2) by lia. apply Z.div_mul;lia. }
 unfold KingdomsArmyScore. eapply kingdoms_bounded_max__game_result with (B:=B).
 - exists (0,1). change (0<=0<1 /\ 1<n/2). lia.
 - intros [i j] HIJ. change (0<=i<j /\ j<n/2) in HIJ.
   cbn [fst snd]. apply NB; apply DR;destruct HS;lia.
Qed.
Lemma kingdoms_greedy_winning_completion__game_result : forall a n k M B,
 4<=n -> n=2*k ->
 (forall x y,0<=x<n ->0<=y<n ->0<=Znth (x*n+y) a 0<=B) ->
 (forall x,0<=x<n ->Znth (x*n+x) a 0=0) ->
 (forall x y,0<=x<n ->0<=y<n ->Znth (x*n+y) a 0=Znth (y*n+x) a 0) ->
 (forall x y u v,0<=x<y ->y<n ->0<=u<v ->v<n ->
  Znth (x*n+y) a 0=Znth (u*n+v) a 0 ->x=u /\ y=v) ->
 KingdomsRowsBest a n n M ->
 exists draft computer_score, KingdomsLegalDraft a n draft /\
 KingdomsArmyScore a n draft 0 M /\
 KingdomsArmyScore a n draft 1 computer_score /\ computer_score<M.
Proof.
 intros a n k M B Hn NK NB DG SY UD RB.
 destruct (kingdoms_threshold_structure__game_result a n M Hn
   ltac:(intros x y HX HY;pose proof (NB x y HX HY);lia) DG SY UD RB)
   as [MP [MT [v [u [w [VR [UR [WR [VU [VW [UW [EVW [EVU VM]]]]]]]]]]]]].
 set (E:=fun x y=>Znth (x*n+y) a 0).
 set (U:=Zrange 0 n).
 assert (IU:forall x,In x U ->0<=x<n) by (intros x HX;apply (proj2 (In_Zrange 0 n x));exact HX).
 assert (UI:forall x,0<=x<n ->In x U) by (intros x HX;apply (proj1 (In_Zrange 0 n x));exact HX).
 assert (ES:forall x y,In x U ->In y U ->E x y=E y x) by (intros;apply SY;auto).
 assert (EM:forall r x y,In r U ->In x U ->In y U ->M<E r x ->M<E r y ->x=y).
 { intros r x y HR HX HY ERX ERY. exact (MT r x y (IU r HR) (IU x HX) (IU y HY) ERX ERY). }
 assert (ED:forall x,In x U ->E x x<M).
 { intros x HX. unfold E. rewrite DG; auto. }
 assert (ME:forall x y,In x U ->In y U ->E x y=M ->x=v \/ x=w).
 { intros x y HX HY EQ. assert (XY:x<>y).
   { intro HH;subst y. pose proof (ED x HX). lia. }
   pose proof (kingdoms_pair_unique__game_result a n x y v w SY UD (IU x HX) (IU y HY)
     VR WR XY VW ltac:(unfold E in EQ;congruence)) as HH. tauto. }
 assert (UL:length U=(2*Z.to_nat k)%nat).
 { apply Nat2Z.inj. rewrite Nat2Z.inj_mul.
   rewrite kingdoms_length_cast__game_result. unfold U.
   rewrite kingdoms_range_length__game_result by lia. change (n=2*Z.of_nat (Z.to_nat k)). lia. }
 destruct (kingdoms_opening_completion__game_result E M U (Z.to_nat k) v u w
   (NoDup_Zrange 0 n) UL ltac:(lia) (UI v VR) (UI u UR) (UI w WR) VU VW UW ES EM ED ME
   EVW EVU ltac:(intros z HZ HNE;apply VM;auto)) as [y [T [TP [GT CT]]]].
 set (Q:=(v,u)::(w,y)::T).
 set (draft:=flat_map (fun xy:Z*Z=>[fst xy;snd xy]) Q).
 assert (LD:KingdomsLegalDraft a n draft).
 { apply kingdoms_pair_trace_legal__game_result; auto;lia. }
 destruct (kingdoms_army_exists__game_result a n k B draft 0 Hn NK ltac:(auto) NB TP) as [ps PS].
 destruct (kingdoms_army_exists__game_result a n k B draft 1 Hn NK ltac:(auto) NB TP) as [cs CS].
 assert (UP:ps<=M).
 { eapply (proj2 (kingdoms_legal_player_upper__game_result a n M draft ltac:(lia) MT LD));exact PS. }
 assert (LOW:M<=ps).
 { destruct PS as [ij [[HI HMAX] EQ]].
   pose proof (HMAX (0,1) ltac:(change (0<=0<1 /\ 1<n/2);rewrite NK;replace (2*k) with (k*2) by lia;rewrite Z.div_mul by lia;lia)) as HV.
   rewrite EQ in HV. change (Znth (v*n+w) a 0<=ps) in HV. lia. }
 assert (PE:ps=M) by lia. subst ps.
 exists draft,cs. split;[exact LD|]. split;[exact PS|]. split;[exact CS|].
 destruct CS as [[i j] [[HI HMAX] EQ]]. change (0<=i<j /\ j<n/2) in HI.
 rewrite <-EQ. cbn [fst snd]. apply CT.
 - apply kingdoms_flat_odd_in__game_result. change (0<=i<Zlength Q).
   pose proof (kingdoms_flat_length__game_result Q).
   pose proof (proj1 (kingdoms_draft_indices__game_result n draft ltac:(lia) TP)).
   assert (n/2=k) by (rewrite NK;replace (2*k) with (k*2) by lia;rewrite Z.div_mul by lia;auto).
   unfold draft in H0. lia.
 - apply kingdoms_flat_odd_in__game_result. change (0<=j<Zlength Q).
   pose proof (kingdoms_flat_length__game_result Q).
   pose proof (proj1 (kingdoms_draft_indices__game_result n draft ltac:(lia) TP)).
   assert (n/2=k) by (rewrite NK;replace (2*k) with (k*2) by lia;rewrite Z.div_mul by lia;auto).
   unfold draft in H0. lia.
Qed.
Lemma kingdoms_game_characterization__game_result : forall a n k M B,
 4<=n -> n=2*k ->
 (forall x y,0<=x<n ->0<=y<n ->0<=Znth (x*n+y) a 0<=B) ->
 (forall x,0<=x<n ->Znth (x*n+x) a 0=0) ->
 (forall x y,0<=x<n ->0<=y<n ->Znth (x*n+y) a 0=Znth (y*n+x) a 0) ->
 (forall x y u v,0<=x<y ->y<n ->0<=u<v ->v<n ->
  Znth (x*n+y) a 0=Znth (u*n+v) a 0 ->x=u /\ y=v) ->
 KingdomsRowsBest a n n M ->KingdomsSpec a n M.
Proof.
 intros a n k M B Hn NK NB DG SY UD RB.
 destruct (kingdoms_greedy_winning_completion__game_result a n k M B Hn NK NB DG SY UD RB)
  as [draft [cs [LD [PS [CS WIN]]]]].
 unfold KingdomsSpec. exists M. split; [split|reflexivity].
 - exists draft,cs. auto.
 - intros score [D [C [LEGAL [PLAYER [COMPUTER WINNER]]]]].
   destruct (kingdoms_threshold_structure__game_result a n M Hn
    ltac:(intros x y HX HY;pose proof (NB x y HX HY);lia) DG SY UD RB) as [MP [MT OP]].
   eapply (proj2 (kingdoms_legal_player_upper__game_result a n M D ltac:(lia) MT LEGAL)); exact PLAYER.
Qed.
Lemma rows_best_zero__initialization : forall a n,
  KingdomsRowsBest a n 0 0.
Proof.
  intros a n.
  unfold KingdomsRowsBest, max_value_of_subset, max_object_of_subset.
  exists 0. split; [split | reflexivity].
  - left. reflexivity.
  - intros b Hb. destruct Hb as [Hb | [row [c [d [Hrow Hrest]]]]].
    + subst b. reflexivity.
    + lia.
Qed.
Lemma row_top_two_zero__initialization : forall a n row,
  KingdomsRowTopTwo a n row 0 0 0.
Proof.
  intros a n row.
  unfold KingdomsRowTopTwo, max_value_of_subset, max_object_of_subset.
  split; exists 0; split; [split | reflexivity | split | reflexivity].
  - left. reflexivity.
  - intros b Hb. destruct Hb as [Hb | [c [Hc Hrest]]].
    + subst b. reflexivity.
    + lia.
  - left. reflexivity.
  - intros b Hb. destruct Hb as [Hb | [c [d [Hcd [Hd Hrest]]]]].
    + subst b. reflexivity.
    + lia.
Qed.
Lemma kingdoms_max_id__row_transitions : forall (P: Z -> Prop) x,
 max_value_of_subset Z.le P (fun v => v) x <->
 P x /\ (forall y, P y -> y <= x).
Proof.
 intros P x. unfold max_value_of_subset, max_object_of_subset.
 split.
 - intros [y [[Hy Hb] E]]. subst; auto.
 - intros [Hx Hb]. exists x; auto.
Qed.
Lemma kingdoms_row_extend__row_transitions : forall a n row column largest second,
 0 <= column -> column <> row ->
 0 <= Znth (row*n+column) a 0 -> 0 <= second <= largest ->
 KingdomsRowTopTwo a n row column largest second ->
 KingdomsRowTopTwo a n row (column+1)
   (Z.max largest (Znth (row*n+column) a 0))
   (Z.max second (Z.min largest (Znth (row*n+column) a 0))).
Proof.
 intros a n row column largest second HC Hne HV HS [HL HT].
 apply kingdoms_max_id__row_transitions in HL.
 apply kingdoms_max_id__row_transitions in HT.
 destruct HL as [ML BL]. destruct HT as [MS BS].
 set (v := Znth (row*n+column) a 0) in *.
 assert (SingleOld: forall c, 0 <= c < column -> c <> row ->
   Znth (row*n+c) a 0 <= largest).
 { intros c Hc Hnr. apply BL. right. exists c. auto. }
 assert (PromoteSingle: forall x,
   (x=0 \/ exists c, 0<=c<column /\ c<>row /\ x=Znth (row*n+c) a 0) ->
   (x=0 \/ exists c, 0<=c<column+1 /\ c<>row /\ x=Znth (row*n+c) a 0)).
 { intros x [E|[c [Hc [Hcr E]]]]; [auto|right; exists c; repeat split; auto; lia]. }
 assert (PromotePair: forall x,
   (x=0 \/ exists c d, 0<=c<d /\ d<column /\ c<>row /\ d<>row /\
    x=Z.min (Znth (row*n+c) a 0) (Znth (row*n+d) a 0)) ->
   (x=0 \/ exists c d, 0<=c<d /\ d<column+1 /\ c<>row /\ d<>row /\
    x=Z.min (Znth (row*n+c) a 0) (Znth (row*n+d) a 0))).
 { intros x [E|[c [d [Hcd [Hd [Hcr [Hdr E]]]]]]];
   [auto|right; exists c,d; repeat split; auto; lia]. }
 assert (MV: v=0 \/ exists c, 0<=c<column+1 /\ c<>row /\ v=Znth (row*n+c) a 0).
 { right; exists column; repeat split; auto; lia. }
 assert (MP: Z.min largest v=0 \/ exists c d,
   0<=c<d /\ d<column+1 /\ c<>row /\ d<>row /\
   Z.min largest v=Z.min (Znth (row*n+c) a 0) (Znth (row*n+d) a 0)).
 { destruct ML as [E|[c [Hc [Hcr E]]]].
   - left. rewrite E, Z.min_l; lia.
   - right. exists c,column. repeat split; auto; try lia.
   }
 split; apply kingdoms_max_id__row_transitions; split.
 - destruct (Z_le_dec largest v).
   + rewrite Z.max_r by lia. exact MV.
   + rewrite Z.max_l by lia. apply PromoteSingle. exact ML.
 - intros x [E|[c [Hc [Hcr E]]]].
   + subst x. pose proof (Z.le_max_l largest v). lia.
   + subst x. destruct (Z.eq_dec c column) as [->|Hnot].
     * apply Z.le_max_r.
     * eapply Z.le_trans; [apply SingleOld; [lia|auto]|apply Z.le_max_l].
 - destruct (Z_le_dec second (Z.min largest v)).
   + rewrite Z.max_r by lia. exact MP.
   + rewrite Z.max_l by lia. apply PromotePair. exact MS.
 - intros x [E|[c [d [Hcd [Hd [Hcr [Hdr E]]]]]]].
   + subst x. pose proof (Z.le_max_l second (Z.min largest v)). lia.
   + subst x. destruct (Z.eq_dec d column) as [->|Hnot].
     * eapply Z.le_trans; [|apply Z.le_max_r].
       apply Z.min_le_compat_r. apply SingleOld; auto; lia.
     * eapply Z.le_trans; [apply BS|apply Z.le_max_l].
       right. exists c,d. repeat split; auto; lia.
Qed.
Lemma kingdoms_row_skip__row_transitions : forall a n row largest second,
 KingdomsRowTopTwo a n row row largest second ->
 KingdomsRowTopTwo a n row (row+1) largest second.
Proof.
 intros a n row largest second [HL HS].
 apply kingdoms_max_id__row_transitions in HL.
 apply kingdoms_max_id__row_transitions in HS.
 destruct HL as [ML BL]. destruct HS as [MS BS].
 split; apply kingdoms_max_id__row_transitions; split.
 - destruct ML as [E|[c [Hc [Hcr E]]]]; [auto|right; exists c; repeat split; auto; lia].
 - intros x [E|[c [Hc [Hcr E]]]]; apply BL; [auto|right; exists c; repeat split; auto; lia].
 - destruct MS as [E|[c [d [Hcd [Hd [Hcr [Hdr E]]]]]]];
   [auto|right; exists c,d; repeat split; auto; lia].
 - intros x [E|[c [d [Hcd [Hd [Hcr [Hdr E]]]]]]]; apply BS;
   [auto|right; exists c,d; repeat split; auto; lia].
Qed.
Lemma kingdoms_rows_extend__row_aggregation :
  forall a n row answer largest second,
    0 <= row < n ->
    KingdomsRowsBest a n row answer ->
    KingdomsRowTopTwo a n row n largest second ->
    KingdomsRowsBest a n (row+1) (Z.max answer second).
Proof.
  intros a n row answer largest second Hr HA HS.
  unfold KingdomsRowsBest, KingdomsRowTopTwo,
    max_value_of_subset, max_object_of_subset in *.
  destruct HA as [av [[Hav HAbound] HeqA]].
  destruct HS as [_ [sv [[Hsv HSbound] HeqS]]].
  simpl in *; subst av; subst sv.
  exists (Z.max answer second). split; [split|reflexivity].
  - destruct (Z_le_dec answer second) as [Hle|Hgt].
    + rewrite Z.max_r by lia.
      destruct Hsv as [Hz|[c [d Hcd]]].
      * left; exact Hz.
      * right. exists row, c, d. intuition lia.
    + rewrite Z.max_l by lia.
      destruct Hav as [Hz|[r [c [d Hrcd]]]].
      * left; exact Hz.
      * right. exists r, c, d. intuition lia.
  - intros v Hv. destruct Hv as [Hz|[r [c [d Hrcd]]]].
    + subst v. specialize (HAbound 0 (or_introl eq_refl)).
      pose proof (Z.le_max_l answer second). lia.
    + destruct (Z_lt_dec r row) as [Hlt|Hge].
      * assert (v <= answer) as Hle.
        { apply HAbound. right. exists r, c, d. intuition lia. }
        pose proof (Z.le_max_l answer second). lia.
      * assert (r = row) by lia. subst r.
        assert (v <= second) as Hle.
        { apply HSbound. right. exists c, d. intuition lia. }
        pose proof (Z.le_max_r answer second). lia.
Qed.
