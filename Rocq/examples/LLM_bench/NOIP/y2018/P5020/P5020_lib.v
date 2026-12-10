From Stdlib Require Export ZArith List Permutation.
Require Export AUXLib.ListLib.
Require Export MaxMinLib.MaxMin MaxMinLib.Interface.
Require Export SimpleC.EE.LLM_bench.Algorithms.coin_change.coin_change_lib.
Import ListNotations.
Local Open Scope Z_scope.

(* Equivalent currency systems represent exactly the same nonnegative amounts.
   ReachableAmount is the existing mathematical closure of adding a coin. *)
Definition EquivalentMoney (a b : list Z) : Prop :=
  forall amount, 0 <= amount ->
    (ReachableAmount a amount <-> ReachableAmount b amount).

(* Minimize over ALL positive currency systems, not just input subsequences. *)
Definition MinimumMoneyTypes (coins : list Z) (answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun basis : list Z => Forall (fun c => 0 < c) basis /\
                           EquivalentMoney coins basis)
    (fun basis : list Z => Zlength basis) answer.


From Stdlib Require Import Lia.
Lemma zero_prefix_store__initialization : forall (table : list Z) s,
  0 <= s -> Forall (eq 0) (sublist 0 s table) ->
  Forall (eq 0) (sublist 0 (s+1) (replace_Znth s 0 table)).
Proof.
  intros table s Hs Hzero.
  destruct (Z_lt_ge_dec s (Zlength table)) as [Hin|Hout].
  - apply (proj2 (AUXLib.MonotonicList.Forall_Znth (eq 0) 0 _)). intros k Hk.
    rewrite Zlength_sublist in Hk by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_sublist by lia. replace (k+0) with k by lia.
    destruct (Z.eq_dec k s) as [->|Hne].
    + rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (eq 0) 0 _) Hzero k) as H.
      rewrite Zlength_sublist in H by lia. specialize (H ltac:(lia)).
      rewrite Znth_sublist in H by lia. replace (k+0) with k in H by lia. exact H.
  - rewrite replace_Znth_nothing by lia.
    assert (Hall : forall h, Zlength table <= h -> sublist 0 h table = table).
    { intros h Hh. unfold sublist. simpl. apply firstn_all2. rewrite Zlength_correct in Hh. lia. }
    rewrite Hall by lia. rewrite Hall in Hzero by lia. exact Hzero.
Qed.
Lemma minimum_empty__initialization : MinimumMoneyTypes nil 0.
Proof.
  unfold MinimumMoneyTypes, min_value_of_subset, min_object_of_subset.
  exists (@nil Z). split.
  - split.
    + split; [constructor| unfold EquivalentMoney; tauto].
    + intros b Hb. apply Zlength_nonneg.
  - reflexivity.
Qed.
Lemma flags_initialized__initialization : forall table hi,
  0 < hi -> hi <= Zlength table ->
  Forall (eq 0) (sublist 0 hi table) ->
  DpReachableTable nil (sublist 0 hi (replace_Znth 0 1 table)) hi.
Proof.
  intros table hi Hhi Hlen Hz.
  apply DpPrefixZeroed_to_DpReachableTable_nil; try lia.
  - rewrite Zlength_sublist by (rewrite Zlength_replace_Znth; lia). lia.
  - split.
    + rewrite Znth_sublist by lia. simpl.
      rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + apply (proj2 (AUXLib.MonotonicList.Forall_Znth (eq 0) 0 _)). intros k Hk.
      rewrite Zlength_sublist in Hk by (rewrite Zlength_sublist by (rewrite Zlength_replace_Znth; lia); lia).
      rewrite Znth_sublist by lia.
      rewrite Znth_sublist by lia.
      rewrite Znth_replace_Znth_Diff by lia.
      pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth (eq 0) 0 _) Hz (k+1)) as H.
      rewrite Zlength_sublist in H by lia.
      specialize (H ltac:(lia)). rewrite Znth_sublist in H by lia.
      replace (k+1+0) with (k+1) in * by lia. exact H.
Qed.
Lemma reach_sum__minimum_extension : forall a x y,
 ReachableAmount a x -> ReachableAmount a y -> ReachableAmount a (x+y).
Proof.
 intros a x y Hx Hy. induction Hy using ReachableAmount_ind.
 - replace (x+0) with x by lia. exact Hx.
 - replace (x+(v+c)) with ((x+v)+c) by lia.
   eapply ReachableAmount_add; eauto.
Qed.
Lemma reach_substitute__minimum_extension : forall a b,
 (forall c, In c a -> 0<c -> ReachableAmount b c) ->
 forall x, ReachableAmount a x -> ReachableAmount b x.
Proof.
 intros a b H x Hr. induction Hr using ReachableAmount_ind.
 - apply ReachableAmount_zero.
 - apply reach_sum__minimum_extension; auto.
Qed.
Lemma reach_self__minimum_extension : forall a c, In c a -> 0<c -> ReachableAmount a c.
Proof.
 intros. replace c with (0+c) by lia. apply ReachableAmount_add; auto using ReachableAmount_zero.
Qed.
Lemma equivalent_refl__minimum_extension : forall a, EquivalentMoney a a.
Proof. unfold EquivalentMoney; tauto. Qed.
Lemma equivalent_trans__minimum_extension : forall a b c,
 EquivalentMoney a b -> EquivalentMoney b c -> EquivalentMoney a c.
Proof. unfold EquivalentMoney; intros; specialize (H amount H1); specialize (H0 amount H1); tauto. Qed.
Lemma equivalent_append__minimum_extension : forall a b c,
 EquivalentMoney a b -> EquivalentMoney (a++[c]) (b++[c]).
Proof.
 intros a b c He x Hx. split; apply reach_substitute__minimum_extension;
 intros v Hv Hp; apply in_app_or in Hv; destruct Hv as [Hv|[<-|[]]].
 - apply ReachableAmount_app_l. apply (proj1 (He v ltac:(lia))). apply reach_self__minimum_extension; auto.
 - apply reach_self__minimum_extension; [apply in_or_app; right; simpl; auto|assumption].
 - apply ReachableAmount_app_l. apply (proj2 (He v ltac:(lia))). apply reach_self__minimum_extension; auto.
 - apply reach_self__minimum_extension; [apply in_or_app; right; simpl; auto|assumption].
Qed.
Lemma equivalent_redundant__minimum_extension : forall a c,
 ReachableAmount a c -> EquivalentMoney a (a++[c]).
Proof.
 intros a c Hc x Hx; split; [apply ReachableAmount_app_l|].
 apply reach_substitute__minimum_extension. intros v Hin Hp.
 apply in_app_or in Hin. destruct Hin as [Hin|[<-|[]]]; auto using reach_self__minimum_extension.
Qed.
Lemma minimum_equivalent__minimum_extension : forall a b n,
 EquivalentMoney a b -> MinimumMoneyTypes a n -> MinimumMoneyTypes b n.
Proof.
 intros a b n He [basis [[[Hpos Hbasis] Hlower] Hlen]].
 exists basis; split; [split|exact Hlen].
 - split; [exact Hpos|]. intros x Hx. specialize (He x Hx); specialize (Hbasis x Hx); tauto.
 - intros other [Hpo Hbo]. apply Hlower. split; [exact Hpo|].
   intros x Hx. specialize (He x Hx); specialize (Hbo x Hx); tauto.
Qed.
Lemma reach_filter_below__minimum_extension : forall b c x,
 ReachableAmount b x -> x<c -> ReachableAmount (filter (fun v => v <? c) b) x.
Proof.
 intros b c x H. induction H using ReachableAmount_ind; intro Hlt.
 - apply ReachableAmount_zero.
 - eapply ReachableAmount_add.
   + apply IHReachableAmount. lia.
   + apply filter_In; split; auto. apply Z.ltb_lt.
     pose proof (ReachableAmount_nonneg _ _ H); lia.
   + assumption.
Qed.
Lemma reach_filter_without_top__minimum_extension : forall b c x,
 ~ In c b -> ReachableAmount b x -> x<=c ->
 ReachableAmount (filter (fun v => v <? c) b) x.
Proof.
 intros b c x Hnot H. induction H using ReachableAmount_ind; intro Hle.
 - apply ReachableAmount_zero.
 - eapply ReachableAmount_add.
   + apply IHReachableAmount. lia.
   + apply filter_In; split; auto. apply Z.ltb_lt.
     pose proof (ReachableAmount_nonneg _ _ H).
     assert (c0<>c) by (intro; subst; contradiction). lia.
   + assumption.
Qed.
Lemma filter_equivalent_old__minimum_extension : forall a c b,
 Forall (fun v => 0<v /\ v<c) a -> 0<c ->
 EquivalentMoney (a++[c]) b ->
 EquivalentMoney a (filter (fun v => v <? c) b).
Proof.
 intros a c b Hsmall Hc He x Hx. split.
 - apply reach_substitute__minimum_extension. intros v Hin Hv.
   apply reach_filter_below__minimum_extension.
   + apply (proj1 (He v ltac:(lia))). apply ReachableAmount_app_l.
     apply reach_self__minimum_extension; auto.
   + rewrite Forall_forall in Hsmall. specialize (Hsmall v Hin). tauto.
 - apply reach_substitute__minimum_extension. intros v Hin Hv.
   apply filter_In in Hin as [Hin Hlt]. apply Z.ltb_lt in Hlt.
   apply (ReachableAmount_app_single_lt a c v Hc Hlt).
   apply (proj2 (He v ltac:(lia))). apply reach_self__minimum_extension; auto.
Qed.
Lemma new_coin_mandatory__minimum_extension : forall a c b,
 Forall (fun v => 0<v /\ v<c) a -> 0<c ->
 ~ ReachableAmount a c -> EquivalentMoney (a++[c]) b -> In c b.
Proof.
 intros a c b Ha Hc Hnot He. destruct (in_dec Z.eq_dec c b); auto.
 exfalso; apply Hnot.
 apply (proj2 (filter_equivalent_old__minimum_extension a c b Ha Hc He c ltac:(lia))).
 apply reach_filter_without_top__minimum_extension; auto; try lia.
 apply (proj1 (He c ltac:(lia))).
 apply reach_self__minimum_extension; auto. apply in_or_app; right; simpl; auto.
Qed.
Lemma filter_length_le__minimum_extension : forall (b:list Z) c,
 Zlength (filter (fun v=>v<?c) b) <= Zlength b.
Proof.
 induction b as [|a b IH]; intros c; simpl; rewrite ?Zlength_nil, ?Zlength_cons; try lia.
 destruct (a <? c); rewrite ?Zlength_cons; specialize (IH c); lia.
Qed.
Lemma filter_length_strict__minimum_extension : forall b c,
 In c b -> Zlength (filter (fun v=>v<?c) b) + 1 <= Zlength b.
Proof.
 induction b as [|a b IH]; intros c Hin; [contradiction|].
 simpl in Hin. simpl filter. rewrite Zlength_cons.
 destruct Hin as [<-|Hin].
 - rewrite Z.ltb_irrefl. pose proof (filter_length_le__minimum_extension b a); lia.
 - specialize (IH c Hin). destruct (a <? c); rewrite ?Zlength_cons; lia.
Qed.
Lemma minimum_fresh__minimum_extension : forall a c answer,
 Forall (fun v => 0<v /\ v<c) a -> 0<c ->
 ~ ReachableAmount a c -> MinimumMoneyTypes a answer ->
 MinimumMoneyTypes (a++[c]) (answer+1).
Proof.
 intros a c answer Ha Hc Hnot [basis [[[Hpos He] Hlower] Hlen]].
 exists (basis++[c]). split.
 - split.
   + split.
     * apply Forall_app; split; auto.
     * apply equivalent_append__minimum_extension; exact He.
   + intros b [Hpb Heb].
     pose proof (filter_equivalent_old__minimum_extension a c b Ha Hc Heb) as Hsmall.
     assert (Forall (fun v : Z => 0<v) (filter (fun v=>v<?c) b)) as Hp.
     { rewrite Forall_forall in *. intros v Hv. apply filter_In in Hv as [Hv _]. auto. }
     specialize (Hlower _ (conj Hp Hsmall)).
     pose proof (new_coin_mandatory__minimum_extension a c b Ha Hc Hnot Heb) as Hin.
     pose proof (filter_length_strict__minimum_extension b c Hin).
     rewrite Zlength_app_cons. lia.
 - rewrite Zlength_app_cons; lia.
Qed.
Lemma dp_begin_coin__minimum_extension : forall prev dp coin limit,
 DpReachableTable prev dp (limit+1) -> 0<coin -> coin<=limit ->
 DpCoinInnerProgress prev coin dp coin limit.
Proof.
 intros prev dp coin limit [Hb Hdp] Hc Hl. split; [exact Hb|]. split.
 - intros k Hk. rewrite Hdp by lia. symmetry. apply ReachableAmount_app_single_below; lia.
 - intros k Hk. apply Hdp; lia.
Qed.
Lemma minimum_positive_extension__minimum_extension : forall a c answer,
 Forall (fun v=>0<v /\ v<=c) a -> 0<c -> MinimumMoneyTypes a answer ->
 (ReachableAmount a c -> MinimumMoneyTypes (a++[c]) answer) /\
 (~ReachableAmount a c -> MinimumMoneyTypes (a++[c]) (answer+1)).
Proof.
 intros a c answer Ha Hc Hmin. split.
 - intros Hr. eapply minimum_equivalent__minimum_extension; [apply equivalent_redundant__minimum_extension; exact Hr|exact Hmin].
 - intros Hnot. apply minimum_fresh__minimum_extension; auto.
   rewrite Forall_forall in *. intros v Hin. specialize (Ha v Hin).
   assert (v<>c).
   { intro He; subst v. apply Hnot. apply reach_self__minimum_extension; auto. }
   lia.
Qed.
Lemma positive_index__minimum_extension : forall (coins:list Z) i c,
 0<=i -> c=Znth i coins 0 -> 0<c -> i<Zlength coins.
Proof.
 intros coins i c Hi He Hc. destruct (Z_lt_ge_dec i (Zlength coins)); auto.
 unfold Znth in He. rewrite nth_overflow in He by (rewrite Zlength_correct in g; lia). lia.
Qed.
Lemma prefix_positive_upper__minimum_extension : forall (coins:list Z) i c,
 increasing coins -> Forall (Z.le 1) coins -> 0<=i -> c=Znth i coins 0 -> 0<c ->
 Forall (fun v=>0<v /\ v<=c) (sublist 0 i coins).
Proof.
 intros coins i c Hinc Hpos Hi He Hc.
 pose proof (positive_index__minimum_extension coins i c Hi He Hc) as Hil.
 apply (proj2 (AUXLib.MonotonicList.Forall_Znth _ 0 _)). intros k Hk.
 rewrite Zlength_sublist in Hk by lia. rewrite Znth_sublist by lia.
 replace (k+0) with k by lia.
 pose proof (proj1 (AUXLib.MonotonicList.Forall_Znth _ 0 _) Hpos k ltac:(lia)) as Hp.
 pose proof (proj2 (AUXLib.MonotonicList.mono_nondec_iff_increasing coins) Hinc) as Hmono.
 unfold AUXLib.MonotonicList.mono_nondec in Hmono. specialize (Hmono k i ltac:(lia) ltac:(lia) ltac:(lia)).
 rewrite <- He in Hmono. lia.
Qed.
Lemma dp_skip_zero__dp_transitions : forall prev coin dp s limit,
  0 < coin -> coin <= s -> s <= limit ->
  DpCoinInnerProgress prev coin dp s limit ->
  Znth (s-coin) dp 0 = 0 ->
  DpCoinInnerProgress prev coin dp (s+1) limit.
Proof.
  intros prev coin dp s limit Hc Hcs Hsl [Hb [Hbefore Hafter]] Hz.
  split; [exact Hb|]. split.
  - intros k Hk. destruct (Z.eq_dec k s) as [->|Hneq].
    + split.
      * intro Hnz. apply ReachableAmount_app_l. apply (proj1 (Hafter s ltac:(lia))); assumption.
      * intro Hr. destruct (ReachableAmount_app_single_inv prev coin s Hc Hr) as [Hr_old|[_ Hr_src]].
        -- apply (proj2 (Hafter s ltac:(lia))); exact Hr_old.
        -- pose proof (proj2 (Hbefore (s-coin) ltac:(lia)) Hr_src) as Hbad. rewrite Hz in Hbad; contradiction.
    + apply Hbefore; lia.
  - intros k Hk. apply Hafter; lia.
Qed.
Lemma dp_finish__dp_transitions : forall prev coin dp s limit,
  s > limit -> s <= limit+1 ->
  DpCoinInnerProgress prev coin dp s limit ->
  DpReachableTable (prev ++ [coin]) dp (limit+1).
Proof. intros prev coin dp s limit Hs Hsl [Hb [Hbefore Hafter]]. split; [exact Hb|]. intros k Hk. apply Hbefore; lia. Qed.
Lemma last_positive_index__dp_transitions : forall (coins:list Z) n i,
  1 <= n -> 0 < Znth (n-1) coins 0 -> 0 <= i < n ->
  0 <= i < Zlength coins.
Proof.
  intros coins n i Hn Hp Hi.
  destruct (Z_lt_ge_dec (n-1) (Zlength coins)) as [Hin|Hout]; [lia|].
  assert (Hz : Znth (n-1) coins 0=0).
  { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
  rewrite Hz in Hp; lia.
Qed.
Lemma forall_znth__insertion_transitions (P : Z -> Prop) l :
  Forall P l <-> forall i, 0 <= i < Zlength l -> P (Znth i l 0).
Proof.
  rewrite Forall_forall.
  split.
  - intros H i Hi. apply H.
    unfold Znth. apply nth_In.
    rewrite Zlength_correct in Hi. lia.
  - intros H x Hx.
    destruct (In_nth l x 0 Hx) as [i [Hi Hnth]].
    assert (Hval : Znth (Z.of_nat i) l 0 = x).
    { unfold Znth. rewrite Nat2Z.id. exact Hnth. }
    rewrite <- Hval.
    apply H. rewrite Zlength_correct. lia.
Qed.
Lemma increasing_indices__insertion_transitions l :
  increasing l <-> forall a b, 0 <= a -> a <= b -> b < Zlength l ->
    Znth a l 0 <= Znth b l 0.
Proof.
  induction l as [|x l IH].
  - rewrite Zlength_nil. simpl. split; intros; lia.
  - rewrite Zlength_cons.
    split.
    + intros H a b Ha Hab Hb.
      destruct (Z.eq_dec a 0) as [-> | Hane].
      * rewrite Znth0_cons.
        destruct (Z.eq_dec b 0) as [-> | Hbne].
        -- rewrite Znth0_cons. lia.
        -- rewrite Znth_cons by lia.
           apply (increasing_aux_head_le_all_In l x); [exact H|].
           unfold Znth. apply nth_In.
           rewrite Zlength_correct in Hb. lia.
      * rewrite !Znth_cons by lia.
        apply IH; try lia.
        apply increasing_aux_tail_increasing with (x := x). exact H.
    + intros H.
      assert (Htail : increasing l).
      { apply IH. intros a b Ha Hab Hb.
        specialize (H (a + 1) (b + 1) ltac:(lia) ltac:(lia) ltac:(lia)).
        rewrite !Znth_cons in H by lia.
        replace (a + 1 - 1) with a in H by lia.
        replace (b + 1 - 1) with b in H by lia.
        exact H. }
      destruct l as [|y l]; [exact I|].
      split; [|exact Htail].
      pose proof (Zlength_nonneg l).
      rewrite Zlength_cons in H.
      specialize (H 0 1 ltac:(lia) ltac:(lia) ltac:(lia)).
      exact H.
Qed.
Lemma forall_replace__insertion_transitions (P : Z -> Prop) l j x :
  0 <= j -> P x -> Forall P l -> Forall P (replace_Znth j x l).
Proof.
  intros Hj Hx Hl.
  destruct (Z_lt_ge_dec j (Zlength l)) as [Hjlt | Hjge].
  - apply (proj2 (forall_znth__insertion_transitions P _)).
    intros t Ht. rewrite Zlength_replace_Znth in Ht.
    destruct (Z.eq_dec t j) as [-> | Hne].
    + rewrite Znth_replace_Znth_Same by lia. exact Hx.
    + rewrite Znth_replace_Znth_Diff by lia.
      exact (proj1 (forall_znth__insertion_transitions P l) Hl t Ht).
  - rewrite replace_Znth_nothing by lia. exact Hl.
Qed.
Lemma increasing_sublist_range__insertion_transitions l lo hi :
  0 <= lo <= hi ->
  (increasing (sublist lo hi l) <->
   forall a b, lo <= a -> a <= b -> b < hi -> b < Zlength l ->
     Znth a l 0 <= Znth b l 0).
Proof.
  intros Hbounds.
  assert (Hlen : Zlength (sublist lo hi l) =
                 Z.max 0 (Z.min hi (Zlength l) - lo)).
  { rewrite Zlength_sublist', Zlength_correct.
    destruct (Z_le_dec hi (Z.of_nat (length l))).
    - rewrite Z.min_l by lia.
      rewrite Nat.min_l by lia. lia.
    - rewrite Z.min_r by lia.
      rewrite Nat.min_r by lia. lia. }
  rewrite increasing_indices__insertion_transitions.
  split.
  - intros H a b Ha Hab Hbi Hbl.
    specialize (H (a - lo) (b - lo) ltac:(lia) ltac:(lia) ltac:(lia)).
    repeat rewrite Znth_sublist in H by lia.
    replace (a - lo + lo) with a in H by lia.
    replace (b - lo + lo) with b in H by lia.
    exact H.
  - intros H a b Ha Hab Hb.
    repeat rewrite Znth_sublist by lia.
    apply H; lia.
Qed.
Lemma increasing_fill_hole__insertion_transitions l i j x :
  0 <= j <= i ->
  increasing (sublist 0 j l) ->
  increasing (sublist (j + 1) (i + 1) l) ->
  (forall p, j < p <= i -> x < Znth p l 0) ->
  (forall p q, 0 <= p < j -> j < q <= i -> Znth p l 0 <= Znth q l 0) ->
  (j = 0 \/ Znth (j - 1) l 0 <= x) ->
  increasing (sublist 0 (i + 1) (replace_Znth j x l)).
Proof.
  intros Hji Hl Hr Hx Hcross Hguard.
  pose proof (proj1 (increasing_sublist_range__insertion_transitions l 0 j ltac:(lia)) Hl) as Hl_indices. clear Hl. rename Hl_indices into Hl.
  pose proof (proj1 (increasing_sublist_range__insertion_transitions l (j + 1) (i + 1) ltac:(lia)) Hr) as Hr_indices. clear Hr. rename Hr_indices into Hr.
  match goal with |- increasing (sublist ?lo ?hi ?contents) => apply (proj2 (increasing_sublist_range__insertion_transitions contents lo hi ltac:(lia))) end.
  intros a b Ha Hab Hbi Hbl. rewrite Zlength_replace_Znth in Hbl.
  destruct (Z_lt_ge_dec j (Zlength l)) as [Hjlt | Hjge].
  - destruct (Z.eq_dec a j) as [-> | Hane].
    + rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec b j) as [-> | Hbne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia.
        specialize (Hx b ltac:(lia)). lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      destruct (Z.eq_dec b j) as [-> | Hbne].
      * rewrite Znth_replace_Znth_Same by lia.
        specialize (Hl a (j - 1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
        destruct Hguard; lia.
      * rewrite Znth_replace_Znth_Diff by lia.
        destruct (Z_lt_ge_dec b j).
        -- apply Hl; lia.
        -- destruct (Z_lt_ge_dec a j).
           ++ apply Hcross; lia.
           ++ apply Hr; lia.
  - rewrite !replace_Znth_nothing by lia.
    apply Hl; lia.
Qed.
Lemma filled_hole_swap__insertion_transitions l k x :
  0 <= k -> k + 1 < Zlength l ->
  Permutation (replace_Znth (k + 1) x l)
    (replace_Znth k x (replace_Znth (k + 1) (Znth k l 0) l)).
Proof.
  revert k.
  induction l as [|v l IH]; intros k Hk Hlen.
  - rewrite Zlength_nil in Hlen. lia.
  - rewrite Zlength_cons in Hlen.
    destruct (Z.eq_dec k 0) as [-> | Hneq].
    + destruct l as [|w tl].
      * rewrite Zlength_nil in Hlen. lia.
      * change (Permutation (v :: x :: tl) (x :: v :: tl)).
        apply perm_swap.
    + rewrite !replace_Znth_cons by lia.
      rewrite Znth_cons by lia.
      replace (k + 1 - 1) with ((k - 1) + 1) by lia.
      apply perm_skip. apply IH; lia.
Qed.
Lemma move_hole_order__insertion_transitions l i j x :
  0 < j <= i -> i < Zlength l ->
  x < Znth (j - 1) l 0 ->
  increasing (sublist 0 j l) ->
  increasing (sublist (j + 1) (i + 1) l) ->
  (forall p, j < p <= i -> x < Znth p l 0) ->
  (forall p q, 0 <= p < j -> j < q <= i -> Znth p l 0 <= Znth q l 0) ->
  let l' := replace_Znth j (Znth (j - 1) l 0) l in
  increasing (sublist 0 (j - 1) l') /\
  increasing (sublist j (i + 1) l') /\
  (forall p, j - 1 < p <= i -> x < Znth p l' 0) /\
  (forall p q, 0 <= p < j - 1 -> j - 1 < q <= i -> Znth p l' 0 <= Znth q l' 0).
Proof.
  intros Hj Hi Hguard Hl Hr Hright Hcross l'.
  pose proof (proj1 (increasing_sublist_range__insertion_transitions l 0 j ltac:(lia)) Hl) as Hl_indices. clear Hl. rename Hl_indices into Hl.
  pose proof (proj1 (increasing_sublist_range__insertion_transitions l (j + 1) (i + 1) ltac:(lia)) Hr) as Hr_indices. clear Hr. rename Hr_indices into Hr.
  unfold l'; clear l'.
  repeat split.
  - match goal with |- increasing (sublist ?lo ?hi ?contents) => apply (proj2 (increasing_sublist_range__insertion_transitions contents lo hi ltac:(lia))) end.
    intros a b Ha Hab Hbi Hbl. rewrite !Znth_replace_Znth_Diff by lia.
    apply Hl; lia.
  - match goal with |- increasing (sublist ?lo ?hi ?contents) => apply (proj2 (increasing_sublist_range__insertion_transitions contents lo hi ltac:(lia))) end.
    intros a b Ha Hab Hbi Hbl.
    destruct (Z.eq_dec a j) as [-> | Hane].
    + rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec b j) as [-> | Hbne].
      * rewrite Znth_replace_Znth_Same by lia. lia.
      * rewrite Znth_replace_Znth_Diff by lia. apply Hcross; lia.
    + rewrite !Znth_replace_Znth_Diff by lia.
      apply Hr; lia.
  - intros p Hp. destruct (Z.eq_dec p j) as [-> | Hpne].
    + rewrite Znth_replace_Znth_Same by lia. exact Hguard.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hright; lia.
  - intros p q Hp Hq. rewrite Znth_replace_Znth_Diff by lia.
    destruct (Z.eq_dec q j) as [-> | Hqne].
    + rewrite Znth_replace_Znth_Same by lia. apply Hl; lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply Hcross; lia.
Qed.
Lemma valid_last_coin__bounds_final_result :
  forall coins n, 1 <= Znth (n - 1) coins 0 -> n - 1 < Zlength coins.
Proof.
  intros coins n Hpositive.
  destruct (Z_lt_ge_dec (n - 1) (Zlength coins)) as [Hvalid | Houtside].
  - exact Hvalid.
  - unfold Znth in Hpositive.
    rewrite nth_overflow in Hpositive.
    + lia.
    + rewrite Zlength_correct in Houtside. lia.
Qed.
Lemma increasing_nth__bounds_final_result :
  forall coins i j,
    increasing coins ->
    (i <= j < length coins)%nat ->
    nth i coins 0 <= nth j coins 0.
Proof.
  induction coins as [| c coins IH]; intros i j Hsorted Hindices.
  - simpl in Hindices. lia.
  - destruct i as [| i], j as [| j]; simpl in *.
    + lia.
    + apply (increasing_aux_head_le_all_In coins c (nth j coins 0)).
      * exact Hsorted.
      * apply nth_In. lia.
    + lia.
    + apply IH.
      * apply (increasing_aux_tail_increasing coins c). exact Hsorted.
      * lia.
Qed.
Lemma minimum_permutation__bounds_final_result :
  forall a b answer,
    Permutation a b ->
    MinimumMoneyTypes b answer ->
    MinimumMoneyTypes a answer.
Proof.
  intros a b answer Hperm Hmin.
  assert (Hequiv : EquivalentMoney a b).
  { intros amount _. split; intro Hreach.
    - eapply ReachableAmount_mono_incl; [| exact Hreach].
      intros c Hin. eapply Permutation_in; eauto.
    - eapply ReachableAmount_mono_incl; [| exact Hreach].
      intros c Hin. eapply Permutation_in; [apply Permutation_sym; exact Hperm | exact Hin]. }
  unfold MinimumMoneyTypes, min_value_of_subset, min_object_of_subset in *.
  destruct Hmin as [basis [[[Hpos Hbasis] Hlower] Hanswer]].
  exists basis. split; [| exact Hanswer].
  split.
  - split; [exact Hpos |].
    intros amount Hamount. transitivity (ReachableAmount b amount).
    + apply Hequiv. exact Hamount.
    + apply Hbasis. exact Hamount.
  - intros candidate [Hcandidate Hcandidate_equiv].
    apply Hlower. split; [exact Hcandidate |].
    intros amount Hamount. transitivity (ReachableAmount a amount).
    + symmetry. apply Hequiv. exact Hamount.
    + apply Hcandidate_equiv. exact Hamount.
Qed.
