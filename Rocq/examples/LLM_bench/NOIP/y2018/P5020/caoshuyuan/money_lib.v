From Stdlib Require Export ZArith List Sorting.Permutation.
From AUXLib Require Export ListLib.
Require Export SimpleC.EE.LLM_bench.Algorithms.quicksort_hoare_swap_index.quicksort_lib.
From MaxMinLib Require Import MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* A payment is a finite sequence of available denominations; repetition is
   unrestricted. This is the mathematical unlimited-supply interpretation. *)
Definition MoneyRepresents (denominations : list Z) (amount : Z) : Prop :=
  exists payment : list Z,
    Forall (fun denomination => In denomination denominations) payment /\
    sum payment = amount.

(* Candidates range over every finite positive-denomination system. Amounts
   are universally quantified without any implementation table bound. *)
Definition MinimumMoney (input : list Z) (answer : Z) : Prop :=
  min_value_of_subset Z.le
    (fun candidate : list Z =>
       Forall (fun denomination => 0 < denomination) candidate /\
       forall amount, 0 <= amount ->
         (MoneyRepresents input amount <-> MoneyRepresents candidate amount))
    (@Zlength Z) answer.

(* A partially updated reachability table. The two mathematical systems may
   coincide, giving the completed-table interpretation without another name. *)
Definition MoneyTable (before after table : list Z)
    (cut limit : Z) : Prop :=
  (forall amount, 0 <= amount < cut ->
     (Znth amount table 0 <> 0 <-> MoneyRepresents after amount)) /\
  (forall amount, cut <= amount <= limit ->
     (Znth amount table 0 <> 0 <-> MoneyRepresents before amount)).

From Stdlib Require Import Lia Bool.
From Stdlib Require Import Lia.
Lemma money_payment_nonnegative__minimum_basis : forall p,
  Forall (fun x => 0 < x) p -> 0 <= sum p.
Proof. intros p H; induction H; simpl; lia. Qed.
Lemma money_represents_nonnegative__minimum_basis : forall A a,
  Forall (fun x => 0 < x) A -> MoneyRepresents A a -> 0 <= a.
Proof.
  intros A a HA [p [Hp <-]]. apply money_payment_nonnegative__minimum_basis.
  eapply Forall_impl; [|exact Hp]. intros x Hx.
  rewrite Forall_forall in HA. auto.
Qed.
Lemma money_filter_length_le__minimum_basis : forall (B : list Z) f,
  Zlength (filter f B) <= Zlength B.
Proof.
  intros B f; induction B as [|x B IH]; simpl; rewrite ?Zlength_nil; try lia.
  destruct (f x); rewrite ?Zlength_cons; lia.
Qed.
Lemma money_filter_length__minimum_basis : forall B c,
  In c B -> Zlength (filter (fun x => Z.ltb x c) B)+1 <= Zlength B.
Proof.
  intros B c; induction B as [|x B IH]; simpl; intros Hin; [contradiction|].
  destruct Hin as [Heq|Hin].
  - subst x. rewrite Z.ltb_irrefl, Zlength_cons.
    pose proof (money_filter_length_le__minimum_basis B (fun x => Z.ltb x c)); lia.
  - specialize (IH Hin). destruct (Z.ltb x c); rewrite ?Zlength_cons; lia.
Qed.
Lemma money_represents_single__minimum_basis : forall A x,
  In x A -> MoneyRepresents A x.
Proof. intros A x H; exists [x]; split; [repeat constructor; auto|simpl; lia]. Qed.
Lemma money_represents_additive__minimum_basis : forall A x y,
  MoneyRepresents A x -> MoneyRepresents A y -> MoneyRepresents A (x+y).
Proof.
  intros A x y [p [Hp Hx]] [q [Hq Hy]]. exists (p++q).
  split; [apply Forall_app; auto|rewrite sum_app, Hx, Hy; reflexivity].
Qed.
Lemma money_represents_substitution__minimum_basis : forall A B,
  (forall x, In x A -> MoneyRepresents B x) ->
  forall a, MoneyRepresents A a -> MoneyRepresents B a.
Proof.
  intros A B H a [p [Hp <-]]. induction Hp.
  - exists []; split; constructor.
  - simpl. apply money_represents_additive__minimum_basis; auto.
Qed.
Lemma money_represents_inclusion__minimum_basis : forall A B,
  (forall x, In x A -> In x B) -> forall a,
  MoneyRepresents A a -> MoneyRepresents B a.
Proof.
  intros A B H. apply money_represents_substitution__minimum_basis.
  intros; apply money_represents_single__minimum_basis; auto.
Qed.
Lemma money_represents_redundant__minimum_basis : forall A c,
  MoneyRepresents A c -> forall a,
  MoneyRepresents (A++[c]) a <-> MoneyRepresents A a.
Proof.
  intros A c H a; split.
  - apply money_represents_substitution__minimum_basis. intros x Hx.
    apply in_app_iff in Hx. destruct Hx as [Hx|[<-|[]]]; auto.
    apply money_represents_single__minimum_basis; auto.
  - apply money_represents_inclusion__minimum_basis. intros; apply in_or_app; auto.
Qed.
Lemma money_payment_member_bound__minimum_basis : forall p x,
  Forall (fun x => 0 < x) p -> In x p -> x <= sum p.
Proof.
  intros p x H; induction H; simpl; intros Hin; [contradiction|].
  pose proof (money_payment_nonnegative__minimum_basis _ H0).
  destruct Hin as [<-|Hin]; [lia|specialize (IHForall Hin); lia].
Qed.
Lemma money_represents_below_insert__minimum_basis : forall A c,
  Forall (fun x => 0<x) A -> 0<c -> forall a, a<c ->
  (MoneyRepresents (A++[c]) a <-> MoneyRepresents A a).
Proof.
  intros A c HA Hc a Ha; split.
  - intros [p [Hp Hsum]]. exists p; split; [|exact Hsum].
    assert (Hpos : Forall (fun x => 0<x) p).
    { eapply Forall_impl; [|exact Hp]. intros x Hx.
      apply in_app_iff in Hx; destruct Hx as [Hx|[<-|[]]]; auto.
      rewrite Forall_forall in HA; auto. }
    apply Forall_forall. intros x Hx.
    rewrite Forall_forall in Hp. specialize (Hp x Hx).
    apply in_app_iff in Hp. destruct Hp as [Hp|[<-|[]]]; auto.
    pose proof (money_payment_member_bound__minimum_basis _ _ Hpos Hx). lia.
  - apply money_represents_inclusion__minimum_basis. intros; apply in_or_app; auto.
Qed.
Lemma money_equiv_append__minimum_basis : forall A B c,
  Forall (fun x => 0<x) A -> Forall (fun x => 0<x) B ->
  (forall a, 0<=a -> (MoneyRepresents A a <-> MoneyRepresents B a)) ->
  forall a, MoneyRepresents (A++[c]) a <-> MoneyRepresents (B++[c]) a.
Proof.
  intros A B c HA HB He a; split; apply money_represents_substitution__minimum_basis;
    intros x Hx; apply in_app_iff in Hx; destruct Hx as [Hx|[<-|[]]].
  - apply (money_represents_inclusion__minimum_basis B (B++[c]));
      [intros; apply in_or_app; auto|].
    rewrite Forall_forall in HA; specialize (HA x Hx).
    apply (proj1 (He x ltac:(lia))).
    apply money_represents_single__minimum_basis; auto.
  - apply money_represents_single__minimum_basis; apply in_or_app; simpl; auto.
  - apply (money_represents_inclusion__minimum_basis A (A++[c]));
      [intros; apply in_or_app; auto|].
    rewrite Forall_forall in HB; specialize (HB x Hx).
    apply (proj2 (He x ltac:(lia))).
    apply money_represents_single__minimum_basis; auto.
  - apply money_represents_single__minimum_basis; apply in_or_app; simpl; auto.
Qed.
Lemma money_payment_filter__minimum_basis : forall B c a,
  Forall (fun x => 0<x) B -> MoneyRepresents B a ->
  (a<c \/ (a=c /\ ~In c B)) ->
  MoneyRepresents (filter (fun x => Z.ltb x c) B) a.
Proof.
  intros B c a HB [p [Hp Hsum]] Ha. exists p; split; [|exact Hsum].
  assert (Hpos : Forall (fun x => 0<x) p).
  { eapply Forall_impl; [|exact Hp]. intros x Hx.
    rewrite Forall_forall in HB; auto. }
  apply Forall_forall; intros x Hx.
  pose proof (money_payment_member_bound__minimum_basis p x Hpos Hx) as Hbound.
  rewrite Forall_forall in Hp. specialize (Hp x Hx).
  apply filter_In; split; auto. apply Z.ltb_lt.
  destruct Ha as [Ha|[Ha Hnot]]; [lia|].
  assert (x<>c) by (intro E; subst x; contradiction). lia.
Qed.
Lemma money_candidate_filter__minimum_basis : forall A c B,
  Forall (fun x => 0<x /\ x<=c) A -> 0<c -> ~MoneyRepresents A c ->
  Forall (fun x => 0<x) B ->
  (forall a, 0<=a -> (MoneyRepresents (A++[c]) a <-> MoneyRepresents B a)) ->
  In c B /\
  (forall a, 0<=a ->
    (MoneyRepresents A a <-> MoneyRepresents (filter (fun x => Z.ltb x c) B) a)) /\
  Zlength (filter (fun x => Z.ltb x c) B)+1 <= Zlength B.
Proof.
  intros A c B HA Hc Hfresh HB He.
  assert (HApos : Forall (fun x => 0<x) A).
  { eapply Forall_impl; [|exact HA]; simpl; tauto. }
  assert (Hforward : forall a, MoneyRepresents A a ->
    MoneyRepresents (filter (fun x => Z.ltb x c) B) a).
  { apply money_represents_substitution__minimum_basis. intros x Hx.
    pose proof HA as HAx; rewrite Forall_forall in HAx; specialize (HAx x Hx).
    assert (x<c).
    { assert (x<>c) by (intro E; subst x; apply Hfresh;
        apply money_represents_single__minimum_basis; auto). lia. }
    apply (money_payment_filter__minimum_basis B c x HB); [|auto].
    apply (proj1 (He x ltac:(lia))). apply money_represents_single__minimum_basis.
    apply in_or_app; auto. }
  assert (Hback : forall a, MoneyRepresents (filter (fun x => Z.ltb x c) B) a ->
    MoneyRepresents A a).
  { apply money_represents_substitution__minimum_basis. intros x Hx.
    apply filter_In in Hx. destruct Hx as [Hx Hlt]; apply Z.ltb_lt in Hlt.
    pose proof HB as HBx; rewrite Forall_forall in HBx; specialize (HBx x Hx).
    apply (proj1 (money_represents_below_insert__minimum_basis A c HApos Hc x Hlt)).
    apply (proj2 (He x ltac:(lia))). apply money_represents_single__minimum_basis; auto. }
  assert (Hin : In c B).
  { destruct (in_dec Z.eq_dec c B) as [Hin|Hnot]; auto. exfalso; apply Hfresh.
    apply Hback. apply (money_payment_filter__minimum_basis B c c HB); [|auto].
    apply (proj1 (He c ltac:(lia))). apply money_represents_single__minimum_basis.
    apply in_or_app; simpl; auto. }
  split; [exact Hin|]. split; [intros; split; auto|].
  apply money_filter_length__minimum_basis; auto.
Qed.
Lemma minimum_money_redundant__minimum_basis : forall A c k,
  MoneyRepresents A c -> MinimumMoney A k -> MinimumMoney (A++[c]) k.
Proof.
  intros A c k Hc. unfold MinimumMoney, min_value_of_subset, min_object_of_subset.
  intros [B [[HB Hmin] Hlen]].
  change (Forall (fun x : Z => 0<x) B /\
    forall a, 0<=a -> (MoneyRepresents A a <-> MoneyRepresents B a)) in HB.
  exists B; split; [split|exact Hlen].
  - change (Forall (fun x : Z => 0<x) B /\
      forall a, 0<=a -> (MoneyRepresents (A++[c]) a <-> MoneyRepresents B a)).
    destruct HB as [HB He]; split; auto. intros a Ha.
    rewrite money_represents_redundant__minimum_basis by auto; auto.
  - intros D HD. apply Hmin.
    change (Forall (fun x : Z => 0<x) D /\
      forall a, 0<=a -> (MoneyRepresents (A++[c]) a <-> MoneyRepresents D a)) in HD.
    change (Forall (fun x : Z => 0<x) D /\
      forall a, 0<=a -> (MoneyRepresents A a <-> MoneyRepresents D a)).
    destruct HD as [HD He]; split; auto. intros a Ha.
    specialize (He a Ha). rewrite money_represents_redundant__minimum_basis in He by auto.
    exact He.
Qed.
Lemma minimum_money_fresh__minimum_basis : forall A c k,
  Forall (fun x => 0<x /\ x<=c) A -> 0<c -> ~MoneyRepresents A c ->
  MinimumMoney A k -> MinimumMoney (A++[c]) (k+1).
Proof.
  intros A c k HA Hc Hfresh.
  assert (HApos : Forall (fun x => 0<x) A).
  { eapply Forall_impl; [|exact HA]; simpl; tauto. }
  unfold MinimumMoney, min_value_of_subset, min_object_of_subset.
  intros [B [[HB Hmin] Hlen]].
  change (Forall (fun x : Z => 0<x) B /\
    forall a, 0<=a -> (MoneyRepresents A a <-> MoneyRepresents B a)) in HB.
  destruct HB as [HB He]. exists (B++[c]); split.
  - split.
    + change (Forall (fun x : Z => 0<x) (B++[c]) /\
        forall a, 0<=a -> (MoneyRepresents (A++[c]) a <-> MoneyRepresents (B++[c]) a)).
      split; [apply Forall_app; split; auto; repeat constructor; auto|].
      intros; apply money_equiv_append__minimum_basis; auto.
    + intros D HD.
      change (Forall (fun x : Z => 0<x) D /\
        forall a, 0<=a -> (MoneyRepresents (A++[c]) a <-> MoneyRepresents D a)) in HD.
      destruct HD as [HD HDe].
      destruct (money_candidate_filter__minimum_basis A c D HA Hc Hfresh HD HDe)
        as [Hin [Hfilter Hsize]].
      assert (Hlow : Zlength B <= Zlength (filter (fun x => Z.ltb x c) D)).
      { apply Hmin.
        change (Forall (fun x : Z => 0<x) (filter (fun x => Z.ltb x c) D) /\
          forall a, 0<=a -> (MoneyRepresents A a <->
            MoneyRepresents (filter (fun x => Z.ltb x c) D) a)).
        split; auto. apply Forall_forall; intros x Hx.
        apply filter_In in Hx; destruct Hx as [Hx _]. rewrite Forall_forall in HD; auto. }
      rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
Qed.
Lemma money_table_insert_start__minimum_basis : forall A c table limit,
  Forall (fun x => 0<x) A -> 0<c -> c<=limit ->
  MoneyTable A A table 0 limit -> MoneyTable A (A++[c]) table c limit.
Proof.
  intros A c table limit HA Hc Hcl [Hbefore Hafter]. split.
  - intros a Ha. rewrite money_represents_below_insert__minimum_basis by (auto; lia).
    apply Hafter; lia.
  - intros a Ha; apply Hafter; lia.
Qed.
Lemma money_prefix_append__minimum_basis : forall sorted i,
  0<=i<Zlength sorted ->
  sublist 0 (i+1) sorted = sublist 0 i sorted ++ [Znth i sorted 0].
Proof.
  intros sorted i Hi. rewrite (sublist_split 0 (i+1) i sorted) by lia.
  rewrite (sublist_single 0) by lia. reflexivity.
Qed.
Lemma money_prefix_bounds__minimum_basis : forall sorted i,
  increasing sorted -> 0<=i<Zlength sorted ->
  (forall k, 0<=k<Zlength sorted -> 1<=Znth k sorted 0) ->
  Forall (fun x => 0<x /\ x<=Znth i sorted 0) (sublist 0 i sorted).
Proof.
  intros sorted i Hinc Hi Hpos.
  apply (proj2 (MonotonicList.Forall_Znth _ 0 _)). intros j Hj.
  rewrite Zlength_sublist in Hj by lia.
  rewrite Znth_sublist0 by lia.
  pose proof (Hpos j ltac:(lia)). split; [lia|].
  apply (proj2 (MonotonicList.mono_nondec_iff_increasing sorted)) in Hinc.
  apply Hinc; lia.
Qed.
Lemma money_payment_remove__table_transitions : forall A c payment,
  Forall (fun d => In d (A ++ [c])) payment ->
  Forall (fun d => In d A) payment \/
  exists rest, Forall (fun d => In d (A ++ [c])) rest /\
               sum payment = c + sum rest.
Proof.
  intros A c payment H; induction H as [|d payment Hd Htail IH].
  - left; constructor.
  - apply in_app_iff in Hd. destruct Hd as [Hd|Hd].
    + destruct IH as [IH|[rest [Hr Hs]]].
      * left; constructor; assumption.
      * right; exists (d::rest); split.
        -- constructor; [apply in_app_iff; left; exact Hd|exact Hr].
        -- change (d + sum payment = c + (d + sum rest)); lia.
    + simpl in Hd. destruct Hd as [Hd|[]]. subst d.
      right; exists payment; split; [exact Htail|reflexivity].
Qed.
Lemma money_represents_insert_recurrence__table_transitions : forall A c amount,
  0 < c -> c <= amount ->
  (MoneyRepresents (A ++ [c]) amount <->
   MoneyRepresents A amount \/ MoneyRepresents (A ++ [c]) (amount-c)).
Proof.
  intros A c amount Hc Hamount; unfold MoneyRepresents; split.
  - intros [payment [Hp Hs]].
    destruct (money_payment_remove__table_transitions A c payment Hp)
      as [Ha|[rest [Hr Hsum]]].
    + left; exists payment; auto.
    + right; exists rest; split; [exact Hr|lia].
  - intros [[payment [Hp Hs]]|[payment [Hp Hs]]].
    + exists payment; split; [|exact Hs].
      eapply Forall_impl; [|exact Hp]. intros d Hd; apply in_app_iff; auto.
    + exists (c::payment); split.
      * constructor; [apply in_app_iff; right; simpl; auto|exact Hp].
      * change (c + sum payment = amount); lia.
Qed.
Lemma money_table_mark_step__table_transitions : forall A c table value limit,
  0 < c <= value -> value <= limit -> Zlength table = limit+1 ->
  MoneyTable A (A++[c]) table value limit ->
  Znth (value-c) table 0 <> 0 ->
  MoneyTable A (A++[c]) (replace_Znth value 1 table) (value+1) limit.
Proof.
  intros A c table value limit Hcv Hvl Hlen [Hafter Hbefore] Hread.
  assert (Hrep : MoneyRepresents (A++[c]) value).
  { apply (proj2 (money_represents_insert_recurrence__table_transitions A c value ltac:(lia) ltac:(lia))).
    right; apply (proj1 (Hafter (value-c) ltac:(lia))); exact Hread. }
  split.
  - intros amount Hamount. destruct (Z.eq_dec amount value) as [->|Hne].
    + rewrite Znth_replace_Znth_Same by lia. split; [intro; exact Hrep|lia].
    + rewrite Znth_replace_Znth_Diff by lia. apply Hafter; lia.
  - intros amount Hamount. rewrite Znth_replace_Znth_Diff by lia.
    apply Hbefore; lia.
Qed.
Lemma money_table_skip_step__table_transitions : forall A c table value limit,
  0 < c <= value -> value <= limit ->
  MoneyTable A (A++[c]) table value limit ->
  Znth (value-c) table 0 = 0 ->
  MoneyTable A (A++[c]) table (value+1) limit.
Proof.
  intros A c table value limit Hcv Hvl [Hafter Hbefore] Hread.
  split.
  - intros amount Hamount. destruct (Z.eq_dec amount value) as [->|Hne].
    + rewrite (Hbefore value ltac:(lia)).
      rewrite money_represents_insert_recurrence__table_transitions by lia.
      split; [auto|]. intros [H|H]; [exact H|].
      apply (proj2 (Hafter (value-c) ltac:(lia))) in H. contradiction.
    + apply Hafter; lia.
  - intros amount Hamount; apply Hbefore; lia.
Qed.
Lemma money_prefix_snoc__table_transitions : forall sorted i,
  0 <= i < Zlength sorted ->
  sublist 0 (i+1) sorted = sublist 0 i sorted ++ [Znth i sorted 0].
Proof.
  intros sorted i Hi. rewrite (sublist_split 0 (i+1) i sorted) by lia.
  rewrite (sublist_single 0 i sorted Hi); reflexivity.
Qed.
Lemma money_bounds_permutation__initialization : forall input sorted n,
  Zlength input = n -> Zlength sorted = n -> Permutation input sorted ->
  (forall k, 0 <= k < n -> 1 <= Znth k input 0 <= 25000) ->
  forall k, 0 <= k < n -> 1 <= Znth k sorted 0 <= 25000.
Proof.
  intros input sorted n Hli Hls Hp Hb k Hk.
  assert (Hall : Forall (fun x : Z => 1 <= x <= 25000) input).
  { apply Forall_forall. intros x Hx.
    apply In_nth with (d := 0) in Hx.
    destruct Hx as [i [Hi Heq]].
    specialize (Hb (Z.of_nat i)).
    unfold Znth in Hb. rewrite Nat2Z.id in Hb.
    rewrite Zlength_correct in Hli.
    rewrite Heq in Hb. apply Hb. lia. }
  assert (Hsorted : Forall (fun x : Z => 1 <= x <= 25000) sorted).
  { eapply Permutation_Forall; eauto. }
  rewrite Forall_forall in Hsorted. apply Hsorted.
  unfold Znth. apply nth_In. rewrite Zlength_correct in Hls. lia.
Qed.
Lemma money_represents_empty__initialization : forall amount,
  MoneyRepresents [] amount <-> amount = 0.
Proof.
  intros amount. split.
  - intros [payment [Hp Hsum]].
    destruct payment as [|x xs].
    + simpl in Hsum. lia.
    + inversion Hp; subst. contradiction.
  - intros ->. exists []. split; [constructor | reflexivity].
Qed.
Lemma minimum_money_empty__initialization : MinimumMoney [] 0.
Proof.
  unfold MinimumMoney, min_value_of_subset, min_object_of_subset.
  exists []. split.
  - split.
    + split; [constructor | intros; tauto].
    + intros b Hb. rewrite Zlength_nil, Zlength_correct. lia.
  - reflexivity.
Qed.
Lemma money_table_zero_initialized__initialization : forall limit zeroes,
  0 <= limit -> Zlength zeroes = limit + 1 ->
  (forall k, 0 <= k < limit + 1 -> Znth k zeroes 0 = 0) ->
  MoneyTable [] [] (replace_Znth 0 1 zeroes) 0 limit.
Proof.
  intros limit zeroes Hl Hlen Hz. unfold MoneyTable. split.
  - intros amount Ha. lia.
  - intros amount Ha. rewrite money_represents_empty__initialization.
    destruct (Z.eq_dec amount 0) as [-> | Hneq].
    + rewrite Znth_replace_Znth_Same by lia. lia.
    + rewrite Znth_replace_Znth_Diff by lia. rewrite Hz by lia. lia.
Qed.
Lemma money_represents_permutation__final_result :
  forall A B, Permutation A B ->
  forall amount, MoneyRepresents A amount <-> MoneyRepresents B amount.
Proof.
  intros A B Hperm amount; split; intros [payment [Hpayment Hsum]];
    exists payment; split; try exact Hsum.
  - eapply Forall_impl; [|exact Hpayment].
    intros coin Hcoin. eapply Permutation_in; eauto.
  - eapply Forall_impl; [|exact Hpayment].
    intros coin Hcoin. eapply Permutation_in; [apply Permutation_sym; exact Hperm|exact Hcoin].
Qed.
Lemma minimum_money_permutation__final_result :
  forall A B, Permutation A B ->
  forall k, MinimumMoney B k -> MinimumMoney A k.
Proof.
  intros A B Hperm k Hmin.
  assert (Heq : forall C,
    (Forall (fun denomination => 0 < denomination) C /\
     forall amount, 0 <= amount ->
       (MoneyRepresents A amount <-> MoneyRepresents C amount)) <->
    (Forall (fun denomination => 0 < denomination) C /\
     forall amount, 0 <= amount ->
       (MoneyRepresents B amount <-> MoneyRepresents C amount))).
  { intros C; split; intros [Hpositive HC]; split; try exact Hpositive;
      intros amount Hamount; specialize (HC amount Hamount);
      pose proof (money_represents_permutation__final_result A B Hperm amount);
      tauto. }
  unfold MinimumMoney, min_value_of_subset, min_object_of_subset in *.
  destruct Hmin as [C [[HC Hlower] Hlength]].
  exists C; split; [split|exact Hlength].
  - apply (proj2 (Heq C)); exact HC.
  - intros D HD. apply Hlower. apply (proj1 (Heq D)); exact HD.
Qed.
