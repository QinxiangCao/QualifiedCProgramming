From Stdlib Require Export ZArith List.
From AUXLib Require Export ListLib MonotonicList.
From MaxMinLib Require Export MaxMin Interface.
Import ListNotations.
Local Open Scope Z_scope.

(* A retained path visits indices in increasing order, starts at the initial
   bank, and every jump has length at least d. upto is an exclusive index. *)
Definition RockChain (rocks : list Z) (d upto : Z) (chain : list Z) : Prop :=
  chain <> [] /\ Znth 0 chain 0 = 0 /\
  Forall (fun r => 0 <= r < upto) chain /\ mono_inc chain /\
  (forall t, 0 <= t < Zlength chain - 1 ->
     d <= Znth (Znth (t + 1) chain 0) rocks 0 -
          Znth (Znth t chain 0) rocks 0).

(* The bank endpoints cannot be removed. Internal removals number
   Zlength rocks - Zlength chain. *)
Definition CanJump (rocks : list Z) (budget d : Z) : Prop :=
  exists chain,
    RockChain rocks d (Zlength rocks) chain /\
    2 <= Zlength chain /\
    Znth (Zlength chain - 1) chain 0 = Zlength rocks - 1 /\
    Zlength rocks - Zlength chain <= budget.

Definition JumpOptimum (rocks : list Z) (budget answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun d : Z => 0 <= d /\ CanJump rocks budget d)
    (fun d : Z => d) answer.

(* Among separated paths inside a prefix, the chosen path has greatest
   cardinality and its endpoint is as early as any path of that cardinality.
   This is a mathematical dominance property, not a replay of the scan. *)
Definition EarliestLongestChain
    (rocks : list Z) (d upto last removed : Z) : Prop :=
  exists chosen,
    RockChain rocks d upto chosen /\
    Zlength chosen = upto - removed /\
    last = Znth (Znth (Zlength chosen - 1) chosen 0) rocks 0 /\
    (forall other, RockChain rocks d upto other ->
       Zlength other <= Zlength chosen /\
       (Zlength other = Zlength chosen ->
         last <= Znth (Znth (Zlength other - 1) other 0) rocks 0)).

From Stdlib Require Import Lia Classical_Prop.
Lemma nonempty_length__greedy_transition : forall (l:list Z),
 l<>[] -> 1<=Zlength l.
Proof. intros [|a l] H; [contradiction|]. rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia. Qed.
Lemma end_app__greedy_transition : forall (p:list Z) x,
 Znth (Zlength (p++[x])-1) (p++[x]) 0=x.
Proof. intros. rewrite Zlength_app_cons. replace (Zlength p+1-1) with (Zlength p) by lia.
 rewrite app_Znth2 by lia. rewrite Z.sub_diag. reflexivity. Qed.
Lemma chain_weaken__greedy_transition : forall a d u v p,
 RockChain a d u p -> u<=v -> RockChain a d v p.
Proof. intros a d u v p [Hn [Hh [Hf [Hm Hg]]]] Huv.
 repeat split; auto. eapply Forall_impl; [|exact Hf]. simpl; intros; lia. Qed.
Lemma chain_prefix__greedy_transition : forall a d u p x,
 RockChain a d u (p++[x]) -> p<>[] -> RockChain a d u p.
Proof.
 intros a d u p x [Hn [Hh [Hf [Hm Hg]]]] Hp.
 pose proof (nonempty_length__greedy_transition p Hp) as Hlen.
 rewrite Forall_app in Hf. destruct Hf as [Hfp Hfx].
 repeat split; auto.
 - rewrite app_Znth1 in Hh by lia. exact Hh.
 - unfold mono_inc in *. intros i j Hi Hij Hj.
   rewrite <- (app_Znth1 0 p [x] i) by lia.
   rewrite <- (app_Znth1 0 p [x] j) by lia.
   apply Hm; rewrite ?Zlength_app_cons; lia.
 - intros t Ht. specialize (Hg t ltac:(rewrite Zlength_app_cons; lia)).
   rewrite !app_Znth1 in Hg by lia. exact Hg.
Qed.
Lemma chain_before_last__greedy_transition : forall a d u p x,
 RockChain a d u (p++[x]) -> Forall (fun r=>0<=r<x) p.
Proof.
 intros a d u p x [Hn [Hh [Hf [Hm Hg]]]].
 apply (proj2 (Forall_Znth (fun r=>0<=r<x) 0 p)). intros t Ht.
 assert (Hbound:0<=Znth t p 0) by
  (rewrite Forall_app in Hf; destruct Hf as [Hf _];
   apply (proj1 (Forall_Znth (fun r=>0<=r<u) 0 p)) with (i:=t) in Hf; tauto).
 split; [exact Hbound|].
 specialize (Hm t (Zlength p) ltac:(lia) ltac:(lia) ltac:(rewrite Zlength_app_cons; lia)).
 rewrite app_Znth1 in Hm by lia.
 rewrite app_Znth2 in Hm by lia. rewrite Z.sub_diag in Hm. exact Hm.
Qed.
Lemma chain_append__greedy_transition : forall a d i p,
 RockChain a d i p ->
 d<=Znth i a 0 - Znth (Znth (Zlength p-1) p 0) a 0 ->
 RockChain a d (i+1) (p++[i]).
Proof.
 intros a d i p Hc Hgap. destruct Hc as [Hn [Hh [Hf [Hm Hg]]]].
 pose proof (nonempty_length__greedy_transition p Hn) as Hlen.
 assert (Hbounds:forall t, 0<=t<Zlength p -> 0<=Znth t p 0<i)
  by (apply (proj1 (Forall_Znth (fun r=>0<=r<i) 0 p)); exact Hf).
 assert (Hi:0<=i) by (pose proof (Hbounds 0 ltac:(lia)); lia).
 repeat split.
 - intro E. apply app_eq_nil in E as [_ E]. discriminate.
 - rewrite app_Znth1 by lia. exact Hh.
 - apply Forall_app; split.
   + eapply Forall_impl; [|exact Hf]. simpl; intros; lia.
   + constructor; [lia|constructor].
 - unfold mono_inc. intros s t Hs Hst Ht.
   rewrite Zlength_app_cons in Ht.
   destruct (Z_lt_ge_dec t (Zlength p)) as [Htp|Htp].
   + rewrite !app_Znth1 by lia. apply Hm; lia.
   + assert (t=Zlength p) by lia. subst t.
     rewrite app_Znth1 by lia. rewrite app_Znth2 by lia. rewrite Z.sub_diag.
     simpl. apply Hbounds; lia.
 - intros t Ht. rewrite Zlength_app_cons in Ht.
   destruct (Z_lt_ge_dec (t+1) (Zlength p)) as [Htp|Htp].
   + rewrite !app_Znth1 by lia. apply Hg; lia.
   + assert (t=Zlength p-1) by lia. subst t.
     rewrite (app_Znth1 0 p [i] (Zlength p-1)) by lia.
     replace (Zlength p-1+1) with (Zlength p) by lia.
     rewrite app_Znth2 by lia. rewrite Z.sub_diag. exact Hgap.
Qed.
Lemma chain_decompose__greedy_transition : forall a d i p,
 1<=i -> RockChain a d (i+1) p ->
 RockChain a d i p \/
 exists q, p=q++[i] /\ RockChain a d i q /\
 d<=Znth i a 0-Znth (Znth (Zlength q-1) q 0) a 0.
Proof.
 intros a d i p Hi Hc.
 destruct Hc as [Hne [Hhead [Hf [Hm Hg]]]].
 destruct (exists_last Hne) as [q [x Heq]]. subst p.
 assert (Hx:0<=x<i+1).
 { rewrite Forall_app in Hf. destruct Hf as [_ Hx]. inversion Hx; auto. }
 assert (Hbefore:Forall (fun r=>0<=r<x) q).
 { eapply chain_before_last__greedy_transition. repeat split; eauto. }
 destruct (Z.eq_dec x i) as [->|Hxi].
 - right. exists q. split; [reflexivity|].
   assert (Hq:q<>[]).
   { intro E. subst q. change (i=0) in Hhead. lia. }
   split.
   + pose proof (chain_prefix__greedy_transition a d (i+1) q i ltac:(repeat split; eauto) Hq) as Hpre.
     destruct Hpre as [A [B [_ [C D]]]]. repeat split; auto.
   + pose proof (nonempty_length__greedy_transition q Hq) as Hlen.
     specialize (Hg (Zlength q-1) ltac:(rewrite Zlength_app_cons; lia)).
     replace (Zlength q-1+1) with (Zlength q) in Hg by lia.
     rewrite app_Znth2 in Hg by lia. rewrite Z.sub_diag in Hg.
     rewrite app_Znth1 in Hg by lia. exact Hg.
 - left. repeat split; auto.
   apply Forall_app. split.
   + eapply Forall_impl; [|exact Hbefore]. simpl; intros; lia.
   + constructor; [lia|constructor].
Qed.
Lemma chain_initial__greedy_transition : forall a d,
 Znth 0 a 0=0 -> EarliestLongestChain a d 1 0 0.
Proof.
 intros a d Hzero. exists [0].
 assert (HC:RockChain a d 1 [0]).
 { repeat split; try discriminate; try reflexivity.
   - constructor; [lia|constructor].
   - apply mono_inc_single.
   - intros t Ht. change (0<=t<0) in Ht. lia. }
 split; [exact HC|]. split; [reflexivity|]. split; [exact (eq_sym Hzero)|].
 intros other [Hne [Hhead [Hf [Hm Hg]]]].
 pose proof (nonempty_length__greedy_transition other Hne) as Hlen.
 assert (Hall:forall t,0<=t<Zlength other -> Znth t other 0=0).
 { intros t Ht. destruct (proj1 (Forall_Znth (fun r=>0<=r<1) 0 other) Hf t Ht) as [Ha Hb]. lia. }
 assert (Hone:Zlength other=1).
 { destruct (Z_le_gt_dec (Zlength other) 1); [lia|].
   specialize (Hm 0 1 ltac:(lia) ltac:(lia) ltac:(lia)).
   rewrite !Hall in Hm by lia. lia. }
 split; [change (Zlength other<=1); lia|]. intros _.
 rewrite Hone. simpl. rewrite Hhead, Hzero. lia.
Qed.
Lemma chain_keep_step__greedy_transition : forall a d i last removed,
 1<=i -> EarliestLongestChain a d i last removed ->
 d<=Znth i a 0-last ->
 EarliestLongestChain a d (i+1) (Znth i a 0) removed.
Proof.
 intros a d i last removed Hi [chosen [Hc [Hlen [Hlast Hdom]]]] Hgap.
 exists (chosen++[i]). split.
 - apply chain_append__greedy_transition; [exact Hc|]. rewrite <- Hlast. exact Hgap.
 - split; [rewrite Zlength_app_cons; lia|]. split.
   + rewrite end_app__greedy_transition. reflexivity.
   + intros other Ho. destruct (chain_decompose__greedy_transition a d i other Hi Ho) as [Hold|[q [-> [Hq Hqgap]]]].
     * specialize (Hdom other Hold). rewrite Zlength_app_cons. split; [lia|]. intros E. lia.
     * specialize (Hdom q Hq). rewrite !Zlength_app_cons. split; [lia|]. intros E.
       replace (Zlength q+1-1) with (Zlength q) by lia. rewrite app_Znth2 by lia. rewrite Z.sub_diag. change (Znth i a 0 <= Znth i a 0). lia.
Qed.
Lemma chain_reject_step__greedy_transition : forall a d i last removed,
 1<=i -> i<Zlength a -> mono_inc a ->
 EarliestLongestChain a d i last removed ->
 Znth i a 0-last<d ->
 EarliestLongestChain a d (i+1) last (removed+1).
Proof.
 intros a d i last removed Hi Hir Hmono [chosen [Hc [Hlen [Hlast Hdom]]]] Hgap.
 exists chosen. split.
 - eapply chain_weaken__greedy_transition; [exact Hc|lia].
 - split; [lia|]. split; [exact Hlast|].
   intros other Ho. destruct (chain_decompose__greedy_transition a d i other Hi Ho) as [Hold|[q [-> [Hq Hqgap]]]].
   + apply Hdom; exact Hold.
   + pose proof (Hdom q Hq) as [Hqlen Hqend].
     assert (Hstrict:Zlength q<Zlength chosen).
     { destruct (Z.eq_dec (Zlength q) (Zlength chosen)) as [Heq|Hneq]; [specialize (Hqend Heq); lia|lia]. }
     split; [rewrite Zlength_app_cons; lia|]. intros Heq.
     rewrite end_app__greedy_transition.
     destruct Hc as [Hne [_ [Hf _]]].
     pose proof (nonempty_length__greedy_transition chosen Hne) as Hpos.
     pose proof (proj1 (Forall_Znth (fun r=>0<=r<i) 0 chosen) Hf (Zlength chosen-1) ltac:(lia)) as [Hb0 Hbi].
     specialize (Hmono (Znth (Zlength chosen-1) chosen 0) i ltac:(lia) ltac:(lia) Hir).
     rewrite Hlast. lia.
Qed.
Lemma rock_upper__greedy_transition : forall a i,
 Forall (Z.ge 1000000000) a -> Znth i a 0<=1000000000.
Proof.
 intros a i Hf. unfold Znth.
 destruct (lt_dec (Z.to_nat i) (length a)) as [Hlt|Hge].
 - rewrite Forall_forall in Hf. assert (Hin:In (nth (Z.to_nat i) a 0) a) by (apply nth_In; exact Hlt). specialize (Hf _ Hin). lia.
 - rewrite nth_overflow by lia. lia.
Qed.
Lemma bank_read__greedy_result : forall ch bank j,
  0 <= j < Zlength ch ->
  Znth j (replace_Znth (Zlength ch - 1) bank ch) 0 =
  if Z.eq_dec j (Zlength ch - 1) then bank else Znth j ch 0.
Proof.
  intros ch bank j Hj. destruct (Z.eq_dec j (Zlength ch - 1)) as [E|E].
  - subst j. apply Znth_replace_Znth_Same. lia.
  - apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma replace_bank_chain__greedy_result : forall rocks d ch,
  mono_inc rocks -> RockChain rocks d (Zlength rocks) ch ->
  2 <= Zlength ch ->
  RockChain rocks d (Zlength rocks)
    (replace_Znth (Zlength ch - 1) (Zlength rocks - 1) ch).
Proof.
  intros rocks d ch Hr [Hne [Hstart [Hbounds [Hmono Hgap]]]] Hlen.
  pose proof (proj1 (Forall_Znth (fun r => 0 <= r < Zlength rocks) 0 ch) Hbounds) as Hb.
  assert (Hlast : 0 <= Znth (Zlength ch - 1) ch 0 < Zlength rocks) by (apply Hb; lia).
  unfold RockChain. rewrite Zlength_replace_Znth.
  split.
  { intro E. apply (f_equal (@Zlength Z)) in E. rewrite Zlength_replace_Znth, Zlength_nil in E. lia. }
  split.
  { rewrite bank_read__greedy_result by lia. destruct (Z.eq_dec 0 (Zlength ch - 1)); lia. }
  split.
  { apply (proj2 (Forall_Znth (fun r => 0 <= r < Zlength rocks) 0 _)).
    intros j Hj. rewrite Zlength_replace_Znth in Hj.
    rewrite bank_read__greedy_result by lia.
    destruct (Z.eq_dec j (Zlength ch - 1)); [lia|apply Hb; lia]. }
  split.
  { unfold mono_inc. intros i j Hi Hij Hj. rewrite Zlength_replace_Znth in Hj.
    rewrite !bank_read__greedy_result by lia.
    destruct (Z.eq_dec i (Zlength ch - 1)); [lia|].
    destruct (Z.eq_dec j (Zlength ch - 1)) as [E|E].
    - subst j. specialize (Hmono i (Zlength ch - 1) Hi ltac:(lia) ltac:(lia)). lia.
    - apply Hmono; lia. }
  intros t Ht. rewrite !bank_read__greedy_result by lia.
  destruct (Z.eq_dec t (Zlength ch - 1)); [lia|].
  destruct (Z.eq_dec (t+1) (Zlength ch - 1)) as [E|E].
  - specialize (Hgap t Ht).
    assert (Hle : Znth (Znth (t+1) ch 0) rocks 0 <= Znth (Zlength rocks - 1) rocks 0).
    { assert (Hidx : 0 <= Znth (t+1) ch 0 < Zlength rocks) by (apply Hb; lia).
      destruct (Z.eq_dec (Znth (t+1) ch 0) (Zlength rocks - 1)) as [Eq|Ne].
      - rewrite Eq. lia.
      - pose proof (Hr (Znth (t+1) ch 0) (Zlength rocks-1) ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
    lia.
  - apply Hgap. exact Ht.
Qed.
Lemma greedy_bank_equivalence__greedy_result : forall rocks n budget d last removed,
  Zlength rocks = n + 2 -> 0 <= n -> 0 <= budget <= n ->
  mono_inc rocks -> Znth 0 rocks 0 = 0 ->
  0 <= d <= Znth (n+1) rocks 0 ->
  EarliestLongestChain rocks d (n+2) last removed ->
  0 <= removed < n+2 ->
  (CanJump rocks budget d <-> removed <= budget).
Proof.
  intros rocks n budget d last removed Hsize Hn Hbudget Hmono Hzero Hd
    [chosen [Hchain [Hclen [Hlast Hbest]]]] Hremoved.
  split.
  - intros [other [Hother [Holen [Hoend Hbudget2]]]].
    rewrite <- Hsize in Hbest. specialize (Hbest other Hother). lia.
  - intros Hgood.
    set (new := replace_Znth (Zlength chosen - 1) (Zlength rocks - 1) chosen).
    assert (Htwo : 2 <= Zlength chosen) by lia.
    assert (Hnewlen : Zlength new = Zlength chosen) by (unfold new; apply Zlength_replace_Znth).
    exists new. split.
    + unfold new. apply replace_bank_chain__greedy_result; auto. rewrite Hsize. exact Hchain.
    + split; [lia|]. split; [|lia].
      rewrite Hnewlen. unfold new. apply Znth_replace_Znth_Same. lia.
Qed.
Lemma chain_length__binary_optimum : forall n,
 Zlength (map Z.of_nat (seq 0 n)) = Z.of_nat n.
Proof. intros. rewrite Zlength_correct, length_map, length_seq. reflexivity. Qed.
Lemma chain_nth__binary_optimum : forall n i,
 0 <= i < Z.of_nat n -> Znth i (map Z.of_nat (seq 0 n)) 0 = i.
Proof.
 intros n i Hi. unfold Znth.
 change (nth (Z.to_nat i) (map Z.of_nat (seq 0 n)) (Z.of_nat 0) = i).
 rewrite map_nth, seq_nth by lia. simpl. apply Z2Nat.id. lia.
Qed.
Lemma jump_distance_downward__binary_optimum : forall rocks budget high low,
 CanJump rocks budget high -> low <= high -> CanJump rocks budget low.
Proof.
 intros rocks budget high low [ch [[Hne [Hfirst [Hr [Hm Hg]]]] Hrest]] Hle.
 exists ch. split; [|exact Hrest].
 repeat split; try assumption. intros t Ht. specialize (Hg t Ht). lia.
Qed.
Lemma zero_feasible__binary_optimum : forall rocks budget,
 2 <= Zlength rocks -> 0 <= budget -> mono_inc rocks -> CanJump rocks budget 0.
Proof.
 intros rocks budget Hlen Hb Hmono.
 exists (map Z.of_nat (seq 0 (length rocks))).
 pose proof (chain_length__binary_optimum (length rocks)) as Hcl.
 rewrite <- Zlength_correct in Hcl.
 split.
 - repeat split.
   + intro E. rewrite E, Zlength_nil in Hcl. lia.
   + apply chain_nth__binary_optimum. rewrite <- Zlength_correct. lia.
   + apply Forall_forall. intros x Hx. apply in_map_iff in Hx.
     destruct Hx as [v [<- Hv]]. apply in_seq in Hv.
     rewrite Zlength_correct. lia.
   + unfold mono_inc. intros i j Hi Hij Hj.
     rewrite Hcl in Hj.
     rewrite !chain_nth__binary_optimum by (rewrite <- Zlength_correct; lia). lia.
   + intros t Ht. rewrite Hcl in Ht.
     rewrite !chain_nth__binary_optimum by (rewrite <- Zlength_correct; lia).
     specialize (Hmono t (t+1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
 - rewrite Hcl. split; [lia|]. split; [|lia].
   apply chain_nth__binary_optimum. rewrite <- Zlength_correct. lia.
Qed.
Lemma distance_bound__binary_optimum : forall rocks n L budget d,
 Zlength rocks = n+2 -> 0<=n -> Znth 0 rocks 0=0 ->
 Znth (n+1) rocks 0=L -> mono_inc rocks -> CanJump rocks budget d -> d<=L.
Proof.
 intros rocks n L budget d Hlen Hn Hzero Hend Hmono
  [ch [[Hne [Hfirst [Hr [Hcm Hg]]]] [Hcl [Hlast Hbudget]]]].
 assert (Hidx : 0<=Znth 1 ch 0 < Zlength rocks).
 { rewrite Forall_forall in Hr. apply Hr. unfold Znth. apply nth_In.
   rewrite Zlength_correct in Hcl. lia. }
 assert (Hbound : Znth (Znth 1 ch 0) rocks 0 <= L).
 { destruct (Z.eq_dec (Znth 1 ch 0) (n+1)) as [E|E].
   - rewrite E, Hend. lia.
   - specialize (Hmono (Znth 1 ch 0) (n+1) ltac:(lia) ltac:(lia) ltac:(lia)).
     rewrite Hend in Hmono. lia. }
 specialize (Hg 0 ltac:(lia)). replace (0+1) with 1 in Hg by lia.
 rewrite Hfirst, Hzero in Hg. lia.
Qed.
Lemma bounded_max__binary_optimum : forall (P:Z->Prop) (n:nat),
 P 0 -> exists a, 0<=a<=Z.of_nat n /\ P a /\
  forall d, 0<=d<=Z.of_nat n -> P d -> d<=a.
Proof.
 intros P n Hzero. induction n as [|n IH].
 - exists 0. repeat split; try assumption; intros; lia.
 - destruct (classic (P (Z.of_nat (S n)))) as [Hp|Hp].
   + exists (Z.of_nat (S n)). repeat split; try assumption; intros; lia.
   + destruct IH as [a [Ha [HP Hmax]]]. exists a.
     split; [lia|]. split; [exact HP|]. intros d Hd HPd.
     apply Hmax; [|exact HPd]. split; [lia|].
     assert (d <> Z.of_nat (S n)) by (intro E; subst d; contradiction). lia.
Qed.
Lemma jump_optimum_exists__binary_optimum : forall rocks n budget L,
 Zlength rocks=n+2 -> 0<=n -> 0<=budget<=n -> 1<=L ->
 Znth 0 rocks 0=0 -> Znth(n+1) rocks 0=L -> mono_inc rocks ->
 exists answer, 0<=answer<=L /\ JumpOptimum rocks budget answer.
Proof.
 intros rocks n budget L Hlen Hn Hb HL Hzero Hend Hmono.
 assert (H0 : CanJump rocks budget 0).
 { apply zero_feasible__binary_optimum; auto; lia. }
 destruct (bounded_max__binary_optimum (fun d => CanJump rocks budget d)
   (Z.to_nat L) H0) as [answer [Ha [Hmem Hmax]]].
 rewrite Z2Nat.id in Ha, Hmax by lia.
 exists answer. split; [exact Ha|].
 unfold JumpOptimum, max_value_of_subset, max_object_of_subset.
 exists answer. split; [|reflexivity]. split; [split; [lia|exact Hmem]|].
 intros d [Hd Hfeas]. apply Hmax; [|exact Hfeas]. split; [exact Hd|].
 eapply distance_bound__binary_optimum; eauto.
Qed.
Lemma nth_coordinate_bounds__arithmetic_and_exit : forall (l : list Z) i,
  Forall (Z.le 0) l -> Forall (Z.ge 1000000000) l ->
  0 <= Znth i l 0 <= 1000000000.
Proof.
  intros l i Hlo Hhi. unfold Znth.
  rewrite Forall_forall in Hlo, Hhi.
  destruct (lt_dec (Z.to_nat i) (length l)) as [Hin | Hout].
  - pose proof (nth_In l 0 Hin) as Hmem.
    specialize (Hlo _ Hmem). specialize (Hhi _ Hmem). lia.
  - rewrite nth_overflow by lia. lia.
Qed.
Lemma midpoint_bounds__arithmetic_and_exit : forall lo hi,
  0 <= lo -> lo < hi ->
  lo + 1 <= lo + Z.quot (hi - lo + 1) 2 <= hi.
Proof.
  intros lo hi Hlo Hlt.
  rewrite Z.quot_div_nonneg by lia.
  assert (Hlower : 1 <= (hi - lo + 1) / 2).
  { apply Z.div_le_lower_bound; lia. }
  assert (Hupper : (hi - lo + 1) / 2 <= hi - lo).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.
