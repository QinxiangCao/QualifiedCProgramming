Require Export Stdlib.ZArith.ZArith Stdlib.Lists.List.
Require Export AUXLib.ListLib.
Require Export SimpleC.EE.LLM_bench.Codeforces.SpecHelpers.
Require Export MaxMinLib.MaxMin MaxMinLib.Interface.
Import ListNotations.
Local Open Scope Z_scope.

Definition BigValue (digits : list Z) : Z :=
  sum_range 0 (Zlength digits - 1) (fun i => Znth i digits 0 * 10 ^ i).
Definition DecimalSlice (digits : list Z) (lo hi : Z) : Z :=
  sum_range lo (hi - 1) (fun i => Znth i digits 0 * 10 ^ (hi - 1 - i)).
Definition PartitionProduct (digits : list Z) (pieces endpoint value : Z) : Prop :=
  exists cuts : list Z,
    Zlength cuts = pieces + 1 /\ Znth 0 cuts 0 = 0 /\
    Znth pieces cuts 0 = endpoint /\
    (forall i, 0 <= i < pieces -> 0 <= Znth i cuts 0 /\ Znth i cuts 0 < Znth (i+1) cuts 0 /\ Znth (i+1) cuts 0 <= endpoint) /\
    value = fold_right Z.mul 1
      (map (fun i => DecimalSlice digits (Znth i cuts 0) (Znth (i+1) cuts 0))
           (Zrange 0 pieces)).
Definition MaximumProduct (digits : list Z) (pieces endpoint value : Z) : Prop :=
  max_value_of_subset Z.le (PartitionProduct digits pieces endpoint) (fun v => v) value.
Definition PrefixMaximum (digits : list Z) (pieces endpoint value : Z) : Prop :=
  max_value_of_subset Z.le
    (fun v => v = 0 \/ PartitionProduct digits pieces endpoint v) (fun v => v) value.
Definition CutMaximum (digits table : list Z) (pieces endpoint next value : Z) : Prop :=
  max_value_of_subset Z.le
    (fun v => v = 0 \/ exists j,
      pieces-1 <= j < next /\
      v = BigValue (sublist (((pieces-1)*41+j)*40) (((pieces-1)*41+j)*40+40) table)
          * DecimalSlice digits j endpoint) (fun v => v) value.
Definition ProductTableProgress (digits table : list Z) (n pieces endpoint : Z) : Prop :=
  (forall p e, 0 <= p <= 7 -> 0 <= e <= 40 ->
    e <= n -> (p < pieces \/ p = pieces /\ e < endpoint) ->
    PrefixMaximum digits p e
      (BigValue (sublist ((p*41+e)*40) ((p*41+e)*40+40) table))) /\
  (forall p e, 0 <= p <= 7 -> 0 <= e <= 40 ->
    (pieces < p \/ p = pieces /\ endpoint < e) ->
    BigValue (sublist ((p*41+e)*40) ((p*41+e)*40+40) table) = 0).

(* All earlier planes and the current plane's completed rows contain zeros. *)
Definition ProductTableCleared
    (cubes : list (list (list Z))) (plane row : Z) : Prop :=
  forall p r, 0 <= p < 8 -> 0 <= r < 41 ->
    p < plane \/ p = plane /\ r < row ->
    Forall (Z.eq 0) (Znth r (Znth p cubes []) []).



From Stdlib Require Import Lia Psatz.
Require Import Stdlib.micromega.Psatz.
From Stdlib Require Import Lia Psatz Ring.
From Stdlib Require Import Lia.
Require Import Stdlib.micromega.Lia.
Lemma empty_big__append_semantics : BigValue [] = 0.
Proof. unfold BigValue, sum_range. change (Sum.sum (fun i:Z => 0<=i<0) (fun i => Znth i [] 0*10^i)=0). apply sum_Z_range_empty; lia. Qed.
Lemma digit_at__append_semantics (P:Z->Prop) l i :
 Forall P l -> 0<=i<Zlength l -> P (Znth i l 0).
Proof.
 intros H Hi. rewrite Forall_forall in H. apply H.
 unfold Znth. apply nth_In. rewrite Zlength_correct in Hi; lia.
Qed.
Lemma forall_write__append_semantics (P:Z->Prop) l i d :
 Forall P l -> P d -> Forall P (replace_Znth i d l).
Proof.
 unfold replace_Znth. generalize (Z.to_nat i). clear i.
 intros p H Hd. revert p. induction H; intros p; destruct p; simpl; constructor; auto.
Qed.
Lemma prefix_value__append_semantics l t :
 0<=t<Zlength l ->
 BigValue(sublist 0 (t+1) l)=BigValue(sublist 0 t l)+Znth t l 0*10^t.
Proof.
 intros Ht. unfold BigValue,sum_range.
 rewrite !Zlength_sublist by lia.
 replace (t+1-0-1+1) with (t+1) by lia.
 replace (t-0-1+1) with t by lia.
 rewrite sum_Z_range_extend_right by lia.
 rewrite Znth_sublist0 by lia.
 f_equal. apply sum_Z_range_ext; intros i Hi.
 rewrite !Znth_sublist0 by lia. reflexivity.
Qed.
Lemma prefix_write__append_semantics (l:list Z) t d :
 0<=t<Zlength l ->
 sublist 0 t (replace_Znth t d l)=sublist 0 t l.
Proof.
 intros Ht. apply (proj2(list_eq_ext _ _ 0)).
 split; [rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia); lia|].
 intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
 rewrite !Znth_sublist0 by lia. apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma suffix_write__append_semantics (l:list Z) t d hi :
 0<=t<hi -> hi<=Zlength l ->
 sublist (t+1) hi (replace_Znth t d l)=sublist(t+1) hi l.
Proof.
 intros Ht Hl. apply (proj2(list_eq_ext _ _ 0)).
 split; [rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia); lia|].
 intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
 rewrite !Znth_sublist by lia. apply Znth_replace_Znth_Diff; lia.
Qed.
Lemma prefix_bound__append_semantics l t :
 Forall (Z.le 0) l -> Forall (Z.ge 9) l ->
 0<=t<=Zlength l -> 0<=BigValue(sublist 0 t l)<10^t.
Proof.
 intros Flo Fhi Ht.
 assert (H : forall p:nat, Z.of_nat p<=Zlength l ->
    0<=BigValue(sublist 0 (Z.of_nat p) l)<10^(Z.of_nat p)).
 { induction p as [|p IH].
   - intros. change (0<=BigValue []<1). rewrite empty_big__append_semantics; lia.
   - rewrite Nat2Z.inj_succ. intros Hlen.
     replace (Z.succ (Z.of_nat p)) with (Z.of_nat p+1) in * by lia.
     rewrite prefix_value__append_semantics by lia.
     pose proof(digit_at__append_semantics (Z.le 0) l (Z.of_nat p) Flo ltac:(lia)).
     pose proof(digit_at__append_semantics (Z.ge 9) l (Z.of_nat p) Fhi ltac:(lia)).
     specialize (IH ltac:(lia)).
     replace (Z.of_nat p+1) with (Z.succ (Z.of_nat p)) by lia.
     rewrite Z.pow_succ_r by lia. pose proof(Z.pow_pos_nonneg 10 (Z.of_nat p) ltac:(lia) ltac:(lia)). nia. }
 specialize (H (Z.to_nat t)). rewrite Z2Nat.id in H by lia. apply H; lia.
Qed.
Lemma full_prefix__append_semantics (l:list Z) t : Zlength l<=t -> sublist 0 t l=l.
Proof. intros H. unfold sublist. simpl. apply firstn_all2. rewrite Zlength_correct in H. lia. Qed.
Lemma prefix_any__append_semantics l t : 0<=t ->
 BigValue(sublist 0 (t+1) l)=BigValue(sublist 0 t l)+Znth t l 0*10^t.
Proof.
 intros Ht. destruct(Z_lt_ge_dec t (Zlength l)).
 - apply prefix_value__append_semantics; lia.
 - rewrite !full_prefix__append_semantics by lia.
   assert(E:Znth t l 0=0). { unfold Znth. apply nth_overflow. rewrite Zlength_correct in g. lia. }
   rewrite E. ring.
Qed.
Lemma any_digit__append_semantics l i :
 Forall(Z.le 0) l -> Forall(Z.ge 9)l -> 0<=i -> 0<=Znth i l 0<=9.
Proof.
 intros A B C. destruct(Z_lt_ge_dec i (Zlength l)).
 - pose proof(digit_at__append_semantics _ l i A ltac:(lia)).
   pose proof(digit_at__append_semantics _ l i B ltac:(lia)). lia.
 - assert(E:Znth i l 0=0). { unfold Znth. apply nth_overflow. rewrite Zlength_correct in g. lia. } rewrite E; lia.
Qed.
Lemma suffix_bridge__append_semantics (l input:list Z) t :
 Zlength input=40 -> 0<=t<40 -> sublist t 40 l=sublist t 40 input ->
 40<=Zlength l.
Proof.
 intros Hi Ht E. apply(f_equal (@length Z)) in E.
 unfold sublist in E. rewrite !length_skipn, !length_firstn in E.
 rewrite Zlength_correct in *. lia.
Qed.
Lemma suffix_step__append_semantics l input t :
 40<=Zlength l -> Zlength input=40 -> 0<=t<40 ->
 sublist t 40 l=sublist t 40 input ->
 Znth t l 0=Znth t input 0 /\ sublist(t+1)40 l=sublist(t+1)40 input.
Proof.
 intros Hl Hi Ht E. split.
 - apply(f_equal(fun a=>Znth 0 a 0)) in E.
   rewrite !Znth_sublist in E by lia. replace(t+0) with t in E by lia. exact E.
 - apply(proj2(list_eq_ext _ _ 0)). split; [rewrite !Zlength_sublist by lia; lia|].
   intros j Hj. rewrite Zlength_sublist in Hj by lia. rewrite !Znth_sublist by lia.
   apply(f_equal(fun a=>Znth (j+1) a 0)) in E. rewrite !Znth_sublist in E by lia.
   replace(j+(t+1)) with(j+1+t) by lia. exact E.
Qed.
Lemma partition_endpoint_bound__table_entries ds p e v :
  0 <= p -> PartitionProduct ds p e v -> p <= e.
Proof.
  intros Hp [cuts [Hlen [Hfirst [Hlast [Hcuts Hv]]]]].
  assert (Hbound : forall m : nat, Z.of_nat m <= p ->
    Z.of_nat m <= Znth (Z.of_nat m) cuts 0).
  { induction m as [|m IH]; intros Hm.
    - simpl. rewrite Hfirst. lia.
    - rewrite Nat2Z.inj_succ in *.
      pose proof (IH ltac:(lia)) as Hprev.
      pose proof (Hcuts (Z.of_nat m) ltac:(lia)) as Hstep.
      replace (Z.succ (Z.of_nat m)) with (Z.of_nat m + 1) by lia.
      lia. }
  pose proof (Hbound (Z.to_nat p) ltac:(rewrite Z2Nat.id by lia; lia)) as H.
  rewrite Z2Nat.id in H by lia. rewrite Hlast in H. exact H.
Qed.
Lemma prefix_empty__table_entries ds p e :
  0 <= p -> e < p -> PrefixMaximum ds p e 0.
Proof.
  intros Hp He. unfold PrefixMaximum, max_value_of_subset, max_object_of_subset.
  exists 0. split; [split|reflexivity].
  - left. reflexivity.
  - intros b [->|H]; [lia|].
    pose proof (partition_endpoint_bound__table_entries ds p e b Hp H). lia.
Qed.
Lemma partition_decompose__table_exits ds p e v :
 1<=p<=7 -> PartitionProduct ds p e v ->
 exists j u, p-1<=j<e /\ PartitionProduct ds (p-1) j u /\ v=u*DecimalSlice ds j e.
Proof.
 intros Hp [cuts [Hl [Hfirst [Hlast [Hcuts Hv]]]]].
 assert (p=1 \/ p=2 \/ p=3 \/ p=4 \/ p=5 \/ p=6 \/ p=7) as Hcases by lia.
 destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]].
 - assert (Hnat:length cuts=2%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c1.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   exists 0, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0] 0) (Znth (i+1) [0] 0)) (Zrange 0 0))). split; [lia|]. split.
   + exists [0]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=3%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c2.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   exists c1, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1] 0) (Znth (i+1) [0;c1] 0)) (Zrange 0 1))). split; [lia|]. split.
   + exists [0;c1]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0) as HC by lia. rewrite HC; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=4%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c3.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   exists c2, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1;c2] 0) (Znth (i+1) [0;c1;c2] 0)) (Zrange 0 2))). split; [lia|]. split.
   + exists [0;c1;c2]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0 \/ i=1) as HC by lia. destruct HC as [-> | ->]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=5%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c4.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   exists c3, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1;c2;c3] 0) (Znth (i+1) [0;c1;c2;c3] 0)) (Zrange 0 3))). split; [lia|]. split.
   + exists [0;c1;c2;c3]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0 \/ i=1 \/ i=2) as HC by lia. destruct HC as [-> | [-> | ->]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=6%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4 as [|c5 t5]; [cbn in Hnat; discriminate|].
   destruct t5; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c5.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   pose proof (Hcuts 4 ltac:(lia)) as C4. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C4.
   exists c4, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1;c2;c3;c4] 0) (Znth (i+1) [0;c1;c2;c3;c4] 0)) (Zrange 0 4))). split; [lia|]. split.
   + exists [0;c1;c2;c3;c4]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3) as HC by lia. destruct HC as [-> | [-> | [-> | ->]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=7%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4 as [|c5 t5]; [cbn in Hnat; discriminate|].
   destruct t5 as [|c6 t6]; [cbn in Hnat; discriminate|].
   destruct t6; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c6.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   pose proof (Hcuts 4 ltac:(lia)) as C4. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C4.
   pose proof (Hcuts 5 ltac:(lia)) as C5. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C5.
   exists c5, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1;c2;c3;c4;c5] 0) (Znth (i+1) [0;c1;c2;c3;c4;c5] 0)) (Zrange 0 5))). split; [lia|]. split.
   + exists [0;c1;c2;c3;c4;c5]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4) as HC by lia. destruct HC as [-> | [-> | [-> | [-> | ->]]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
 - assert (Hnat:length cuts=8%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4 as [|c5 t5]; [cbn in Hnat; discriminate|].
   destruct t5 as [|c6 t6]; [cbn in Hnat; discriminate|].
   destruct t6 as [|c7 t7]; [cbn in Hnat; discriminate|].
   destruct t7; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c7.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   pose proof (Hcuts 4 ltac:(lia)) as C4. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C4.
   pose proof (Hcuts 5 ltac:(lia)) as C5. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C5.
   pose proof (Hcuts 6 ltac:(lia)) as C6. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C6.
   exists c6, (fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i [0;c1;c2;c3;c4;c5;c6] 0) (Znth (i+1) [0;c1;c2;c3;c4;c5;c6] 0)) (Zrange 0 6))). split; [lia|]. split.
   + exists [0;c1;c2;c3;c4;c5;c6]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
     * intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5) as HC by lia. destruct HC as [-> | [-> | [-> | [-> | [-> | ->]]]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
     * reflexivity.
   + cbv -[DecimalSlice Z.mul] in Hv |- *. rewrite Hv. ring.
Qed.
Lemma partition_extend__table_exits ds p e j u :
 1<=p<=7 -> p-1<=j<e -> PartitionProduct ds (p-1) j u ->
 PartitionProduct ds p e (u*DecimalSlice ds j e).
Proof.
 intros Hp Hj [cuts [Hl [Hfirst [Hlast [Hcuts Hu]]]]].
 assert (p=1 \/ p=2 \/ p=3 \/ p=4 \/ p=5 \/ p=6 \/ p=7) as Hcases by lia.
 destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]].
 - assert (Hnat:length cuts=1%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst j.
   exists [0;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0) as HC by lia. rewrite HC; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=2%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c1.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   exists [0;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1) as HC by lia. destruct HC as [-> | ->]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=3%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c2.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   exists [0;c1;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1 \/ i=2) as HC by lia. destruct HC as [-> | [-> | ->]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=4%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c3.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   exists [0;c1;c2;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3) as HC by lia. destruct HC as [-> | [-> | [-> | ->]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=5%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c4.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   exists [0;c1;c2;c3;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4) as HC by lia. destruct HC as [-> | [-> | [-> | [-> | ->]]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=6%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4 as [|c5 t5]; [cbn in Hnat; discriminate|].
   destruct t5; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c5.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   pose proof (Hcuts 4 ltac:(lia)) as C4. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C4.
   exists [0;c1;c2;c3;c4;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5) as HC by lia. destruct HC as [-> | [-> | [-> | [-> | [-> | ->]]]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
 - assert (Hnat:length cuts=7%nat) by (rewrite Zlength_correct in Hl; lia).
   destruct cuts as [|c0 t0]; [cbn in Hnat; discriminate|].
   destruct t0 as [|c1 t1]; [cbn in Hnat; discriminate|].
   destruct t1 as [|c2 t2]; [cbn in Hnat; discriminate|].
   destruct t2 as [|c3 t3]; [cbn in Hnat; discriminate|].
   destruct t3 as [|c4 t4]; [cbn in Hnat; discriminate|].
   destruct t4 as [|c5 t5]; [cbn in Hnat; discriminate|].
   destruct t5 as [|c6 t6]; [cbn in Hnat; discriminate|].
   destruct t6; [|cbn in Hnat; discriminate].
   cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in Hfirst, Hlast. subst c0. subst c6.
   pose proof (Hcuts 0 ltac:(lia)) as C0. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C0.
   pose proof (Hcuts 1 ltac:(lia)) as C1. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C1.
   pose proof (Hcuts 2 ltac:(lia)) as C2. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C2.
   pose proof (Hcuts 3 ltac:(lia)) as C3. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C3.
   pose proof (Hcuts 4 ltac:(lia)) as C4. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C4.
   pose proof (Hcuts 5 ltac:(lia)) as C5. cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul] in C5.
   exists [0;c1;c2;c3;c4;c5;j;e]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
   + intros i Hi. assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6) as HC by lia. destruct HC as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; cbv -[Z.le Z.lt Z.ge Z.gt DecimalSlice Z.mul]; lia.
   + cbv -[DecimalSlice Z.mul] in Hu |- *. rewrite Hu. ring.
Qed.
Lemma slice_nonneg__table_exits ds lo hi :
 Forall (Z.le 0) ds -> 0<=DecimalSlice ds lo hi.
Proof.
 intros Hd. assert (HN:forall l:list Z, Forall (Z.le 0) l -> forall n, 0<=nth n l 0).
 { intros l Hl. induction Hl; intros n; [destruct n; rewrite ?nth_nil; simpl; lia|destruct n; simpl; auto]. }
 unfold DecimalSlice, sum_range. apply sum_nonneg. intros i Hi.
 apply Z.mul_nonneg_nonneg; [unfold Znth; apply HN; exact Hd|apply Z.pow_nonneg; lia].
Qed.
Lemma completed_cut_prefix__table_exits ds tab n p e w :
 1<=p<=7 -> p<=e<=n -> n<=40 -> Forall (Z.le 0) ds ->
 ProductTableProgress ds tab n p e -> CutMaximum ds tab p e e w ->
 PrefixMaximum ds p e w.
Proof.
 intros Hp He Hn Hd [Hdone Hzero] [a [[Ha Hmax] Haw]]. subst w.
 unfold PrefixMaximum, max_value_of_subset, max_object_of_subset.
 exists a. split; [split|reflexivity].
 - destruct Ha as [Ha|[j [Hj Ha]]].
   + left; exact Ha.
   + pose proof (Hdone (p-1) j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HM.
     destruct HM as [u [[Hu Hub] Huval]]. subst u.
     destruct Hu as [Hu|Hu].
     * left. rewrite Ha, Hu. ring.
     * right. rewrite Ha. apply partition_extend__table_exits; auto.
 - intros b Hb. destruct Hb as [->|Hb].
   + apply Hmax; left; reflexivity.
   + destruct (partition_decompose__table_exits ds p e b Hp Hb) as [j [u [Hj [Hu Hbval]]]].
     pose proof (Hdone (p-1) j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as HM.
     destruct HM as [m [[Hm Hmb] Hmv]].
     pose proof (Hmb u (or_intror Hu)) as Hle.
     pose proof (slice_nonneg__table_exits ds j e Hd) as Hnonneg.
     assert (HC: BigValue (sublist (((p-1)*41+j)*40) (((p-1)*41+j)*40+40) tab) * DecimalSlice ds j e <= a).
     { apply Hmax. right. exists j. split; [exact Hj|reflexivity]. }
     change (m=BigValue (sublist (((p-1)*41+j)*40) (((p-1)*41+j)*40+40) tab)) in Hmv. rewrite Hmv in Hle. rewrite Hbval. nia.
Qed.
Lemma slice_empty__candidate_step ds lo :
 DecimalSlice ds lo lo = 0.
Proof.
 unfold DecimalSlice, sum_range.
 replace (lo-1+1) with lo by lia.
 apply sum_Z_range_empty; lia.
Qed.
Lemma decimal_slice_append__candidate_step ds lo hi :
 0 <= lo <= hi ->
 DecimalSlice ds lo (hi+1) =
 10 * DecimalSlice ds lo hi + Znth hi ds 0.
Proof.
 intros Hrange. unfold DecimalSlice, sum_range.
 replace (hi+1-1) with hi by lia.
 replace (hi-1+1) with hi by lia.
 rewrite sum_Z_range_extend_right by lia.
 replace (hi-hi) with 0 by lia. cbn [Z.pow]. rewrite Z.mul_1_r.
 f_equal.
 rewrite <- sum_Z_range_factor_l.
 apply sum_Z_range_ext. intros i Hi.
 replace (hi-i) with (Z.succ (hi-1-i)) by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma decimal_slice_bound__candidate_step ds lo hi :
 Forall (fun x => 0<=x<=9) ds ->
 0<=lo<=hi -> hi<=Zlength ds ->
 0<=DecimalSlice ds lo hi<10^(hi-lo).
Proof.
 intros Hd.
 assert (H : forall m:nat, forall lo hi,
   0<=lo<=hi -> hi<=Zlength ds -> hi-lo=Z.of_nat m ->
   0<=DecimalSlice ds lo hi<10^(hi-lo)).
 { induction m as [|m IH]; intros l h Hlh Hlen Hdiff.
   - assert(h=l) by lia. subst h. rewrite slice_empty__candidate_step.
     replace (l-l) with 0 by lia. cbn; lia.
   - assert (Hprev:0<=DecimalSlice ds l (h-1)<10^(h-1-l)).
     { eapply IH; try lia. }
     assert (Hdlast:0<=Znth (h-1) ds 0<=9).
     { apply Forall_Znth; auto; lia. }
     pose proof (decimal_slice_append__candidate_step ds l (h-1) ltac:(lia)) as E.
     replace (h-1+1) with h in E by lia. rewrite E.
     assert(Hpow:10^(h-l)=10*10^(h-1-l)).
     { replace (h-l) with (Z.succ(h-1-l)) by lia.
       rewrite Z.pow_succ_r by lia. reflexivity. }
     rewrite Hpow. nia. }
 intros Hlh Hlen.
 eapply (H (Z.to_nat(hi-lo))); lia.
Qed.
Lemma range_cons__candidate_step s e :
 s<e -> Zrange s e = s::Zrange (s+1) e.
Proof.
 intros H. unfold Zrange.
 replace(e-s) with (Z.succ(e-(s+1))) by lia.
 rewrite Z2Nat.inj_succ by lia. reflexivity.
Qed.
Lemma product_range_bound__candidate_step ds cuts start finish :
 Forall (fun x => 0<=x<=9) ds ->
 start<=finish ->
 (forall i, start<=i<finish ->
   0<=Znth i cuts 0<Znth(i+1) cuts 0 /\
   Znth(i+1) cuts 0<=Znth finish cuts 0) ->
 Znth finish cuts 0<=Zlength ds ->
 0<=fold_right Z.mul 1
  (map (fun i=>DecimalSlice ds (Znth i cuts 0) (Znth(i+1) cuts 0))
       (Zrange start finish))
 <=10^(Znth finish cuts 0-Znth start cuts 0).
Proof.
 intros Hd.
 assert (H : forall m:nat, forall s e,
 s<=e -> e-s=Z.of_nat m ->
 (forall i,s<=i<e ->
   0<=Znth i cuts 0<Znth(i+1) cuts 0 /\
   Znth(i+1) cuts 0<=Znth e cuts 0) ->
 Znth e cuts 0<=Zlength ds ->
 0<=fold_right Z.mul 1
  (map (fun i=>DecimalSlice ds (Znth i cuts 0) (Znth(i+1) cuts 0))
    (Zrange s e))<=10^(Znth e cuts 0-Znth s cuts 0)).
 { induction m as [|m IH]; intros s e Hse Hdiff Hcuts Hlen.
   - assert(e=s) by lia. subst e.
     unfold Zrange. replace(s-s) with 0 by lia. cbn. lia.
   - rewrite range_cons__candidate_step by lia. cbn [map fold_right].
     pose proof (Hcuts s ltac:(lia)) as [Hfirst Hlast].
     pose proof (decimal_slice_bound__candidate_step ds
       (Znth s cuts 0) (Znth(s+1) cuts 0) Hd ltac:(lia) ltac:(lia)) as Hhead.
     pose proof (IH (s+1) e ltac:(lia) ltac:(lia)
       ltac:(intros;apply Hcuts;lia) Hlen) as Htail.
     assert(Horder:Znth(s+1) cuts 0<=Znth e cuts 0) by lia.
     assert(Hpow:10^(Znth e cuts 0-Znth s cuts 0)=
       10^(Znth(s+1) cuts 0-Znth s cuts 0)*
       10^(Znth e cuts 0-Znth(s+1) cuts 0)).
     { rewrite <- Z.pow_add_r by lia. f_equal;lia. }
     rewrite Hpow. nia. }
 intros Hse Hcuts Hlen.
 eapply (H (Z.to_nat(finish-start))); try eassumption.
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma partition_product_bound__candidate_step ds p e v :
 Forall (fun x=>0<=x<=9) ds ->
 0<=p -> 0<=e<=Zlength ds ->
 PartitionProduct ds p e v -> 0<=v<=10^e.
Proof.
 intros Hd Hp He [cuts [Hlen [Hfirst [Hlast [Hcuts Hv]]]]].
 subst v.
 pose proof (product_range_bound__candidate_step ds cuts 0 p Hd
  ltac:(lia) ltac:(intros i Hi;rewrite Hlast;pose proof (Hcuts i Hi);lia)
  ltac:(rewrite Hlast;lia)) as H.
 rewrite Hlast,Hfirst,Z.sub_0_r in H. exact H.
Qed.
Lemma prefix_max_bound__candidate_step ds p e v :
 Forall (fun x=>0<=x<=9) ds ->
 0<=p -> 0<=e<=Zlength ds ->
 PrefixMaximum ds p e v -> 0<=v<=10^e.
Proof.
 intros Hd Hp He.
 unfold PrefixMaximum,max_value_of_subset,max_object_of_subset.
 intros [a [[Ha Hmax] Heq]]. change (a=v) in Heq. subst a.
 destruct Ha as [Hz|Hpart].
 - subst v. pose proof (Z.pow_nonneg 10 e ltac:(lia));lia.
 - eapply partition_product_bound__candidate_step; eauto.
Qed.
Lemma candidate_no_truncation__candidate_step ds p cut s factor :
 Forall (fun x=>0<=x<=9) ds ->
 0<=p -> 0<=cut<=s -> s<Zlength ds -> s<40 ->
 PrefixMaximum ds p cut factor ->
 0<=factor*DecimalSlice ds cut(s+1)<10^40.
Proof.
 intros Hd Hp Hcut Hs H40 Hmax.
 pose proof (prefix_max_bound__candidate_step ds p cut factor Hd Hp ltac:(lia) Hmax) as Hf.
 pose proof (decimal_slice_bound__candidate_step ds cut(s+1) Hd ltac:(lia) ltac:(lia)) as Hslice.
 assert(Hpositive:0<10^cut) by (apply Z.pow_pos_nonneg;lia).
 assert(Hpow:10^cut*10^(s+1-cut)=10^(s+1)).
 { rewrite <- Z.pow_add_r by lia. f_equal;lia. }
 assert(Htotal:0<=factor*DecimalSlice ds cut(s+1)<10^(s+1)) by nia.
 assert(Hmono:10^(s+1)<=10^40) by (apply Z.pow_le_mono_r;lia).
 lia.
Qed.
Lemma cut_max_extend__cut_update digits table p e j best candidate :
  p-1 <= j ->
  CutMaximum digits table p e j best ->
  candidate = BigValue (sublist (((p-1)*41+j)*40) (((p-1)*41+j)*40+40) table) *
    DecimalSlice digits j e ->
  CutMaximum digits table p e (j+1) (Z.max best candidate).
Proof.
  intros Hj Hbest Hcand.
  unfold CutMaximum, max_value_of_subset, max_object_of_subset in *.
  destruct Hbest as [b [[Hb Hupper] Hbeq]]. subst b.
  destruct (Z_le_gt_dec best candidate) as [Hle|Hgt].
  - rewrite Z.max_r by lia.
    exists candidate. split; [split|reflexivity].
    + right. exists j. split; [lia|exact Hcand].
    + intros v [Hv|[q [Hq Hv]]].
      * subst v. apply Z.le_trans with best; [apply Hupper; left; reflexivity|lia].
      * destruct (Z_lt_ge_dec q j).
        -- apply Z.le_trans with best; [apply Hupper; right; exists q; split; [lia|exact Hv]|lia].
        -- assert (q=j) by lia. subst q. rewrite Hv. symmetry in Hcand. lia.
  - rewrite Z.max_l by lia.
    exists best. split; [split|reflexivity].
    + destruct Hb as [Hz|[q [Hq Hv]]]; [left; exact Hz|].
      right. exists q. split; [lia|exact Hv].
    + intros v [Hv|[q [Hq Hv]]].
      * apply Hupper. left. exact Hv.
      * destruct (Z_lt_ge_dec q j).
        -- apply Hupper. right. exists q. split; [lia|exact Hv].
        -- assert(q=j) by lia. subst q. rewrite Hv. lia.
Qed.
Lemma prefix_length_lower__cut_update (l:list Z) a :
  0<=a -> Zlength (sublist 0 a l)=a -> a<=Zlength l.
Proof.
  intros Ha Hlen. rewrite Zlength_sublist' in Hlen. rewrite Zlength_correct. lia.
Qed.
Lemma suffix_length_lower__cut_update (l:list Z) a n :
  0<=a<n -> Zlength (sublist a n l)=n-a -> n<=Zlength l.
Proof.
  intros Ha Hlen. rewrite Zlength_sublist' in Hlen. rewrite Zlength_correct. lia.
Qed.
Lemma splice_length__cut_update (old acc:list Z) a n :
  Zlength(sublist 0 a old)=a -> Zlength acc=40 ->
  Zlength(sublist (a+40) n old)=n-a-40 ->
  Zlength(sublist 0 a old ++ acc ++ sublist (a+40) n old)=n.
Proof. intros. rewrite !Zlength_app. lia. Qed.
Lemma splice_read__cut_update (old acc:list Z) a n t :
  0<=a -> a+40<=n ->
  Zlength(sublist 0 a old)=a -> Zlength acc=40 ->
  0<=t<n -> (t<a \/ a+40<=t) ->
  Znth t (sublist 0 a old ++ acc ++ sublist(a+40) n old) 0 = Znth t old 0.
Proof.
  intros Ha Han Hpre Hacc Ht Houtside.
  destruct Houtside as [Hlo|Hhi].
  - rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia. reflexivity.
  - rewrite app_Znth2 by lia. rewrite Hpre.
    rewrite app_Znth2 by lia. rewrite Hacc.
    rewrite Znth_sublist by lia. f_equal. lia.
Qed.
Lemma splice_block__cut_update (old acc:list Z) a n l r :
  0<=a -> a+40<=n ->
  Zlength(sublist 0 a old)=a -> Zlength acc=40 ->
  Zlength(sublist(a+40) n old)=n-a-40 ->
  0<=l<=r -> r<=n -> (r<=a \/ a+40<=l) ->
  sublist l r (sublist 0 a old ++ acc ++ sublist(a+40) n old)=sublist l r old.
Proof.
  intros Ha Han Hp Hac Hs Hlr Hr Hdis.
  destruct (Z.eq_dec l r) as [Heq|Hneq].
  { subst r. unfold sublist. rewrite !skipn_all2 by (rewrite length_firstn; lia). reflexivity. }
  assert(Hold : r<=Zlength old).
  { destruct Hdis as [Hbefore|Hafter].
    - pose proof (prefix_length_lower__cut_update old a Ha Hp). lia.
    - destruct(Z_lt_ge_dec (a+40) n).
      + pose proof(suffix_length_lower__cut_update old (a+40) n ltac:(lia) ltac:(lia)). lia.
      + lia.
  }
  apply (proj2 (list_eq_ext _ _ 0)).
  split.
  - rewrite !Zlength_sublist; try lia.
    rewrite splice_length__cut_update with (n:=n) by assumption. lia.
  - intros t Ht.
    rewrite Zlength_sublist in Ht by
      (try rewrite splice_length__cut_update with(n:=n) by assumption; lia).
    rewrite !Znth_sublist by lia.
    apply splice_read__cut_update; try assumption; lia.
Qed.
Lemma splice_current__cut_update (old acc:list Z) a n :
  0<=a -> a+40<=n ->
  Zlength(sublist 0 a old)=a -> Zlength acc=40 ->
  Zlength(sublist(a+40) n old)=n-a-40 ->
  sublist a (a+40) (sublist 0 a old ++ acc ++ sublist(a+40) n old)=acc.
Proof.
 intros Ha Han Hp Hac Hs.
 apply (proj2(list_eq_ext _ _ 0)). split.
 - rewrite Zlength_sublist by
     (rewrite splice_length__cut_update with(n:=n) by assumption; lia). lia.
 - intros t Ht.
   rewrite Zlength_sublist in Ht by
     (rewrite splice_length__cut_update with(n:=n) by assumption; lia).
   rewrite Znth_sublist by lia.
   rewrite app_Znth2 by lia. rewrite Hp.
   replace(t+a-a) with t by lia.
   rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma forall_sublist__cut_update {A:Type} (P:A->Prop) lo hi l :
 Forall P l -> Forall P (sublist lo hi l).
Proof.
 intros H. unfold sublist. apply Forall_forall. intros x Hx.
 apply Forall_forall with (x:=x) in H; [exact H|].
 assert (Hfirst : In x (firstn (Z.to_nat hi) l)).
 { rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) l)). apply in_or_app. right. exact Hx. }
 rewrite <- (firstn_skipn (Z.to_nat hi) l). apply in_or_app. left. exact Hfirst.
Qed.
Lemma progress_splice__cut_update digits old acc n p e :
  1<=p<=7 -> p<=e<=40 ->
  Zlength(sublist 0 ((p*41+e)*40) old)=(p*41+e)*40 ->
  Zlength acc=40 ->
  Zlength(sublist ((p*41+e)*40+40) 13120 old)=13120-(p*41+e)*40-40 ->
  ProductTableProgress digits old n p e ->
  ProductTableProgress digits
   (sublist 0 ((p*41+e)*40) old ++ acc ++
    sublist ((p*41+e)*40+40) 13120 old) n p e.
Proof.
 intros Hp He Hpre Hacc Hs [Hpast Hfuture]. split.
 - intros q r Hq Hr Hrn Hdone.
   rewrite splice_block__cut_update with(n:=13120); try assumption; try nia.
   apply Hpast; assumption.
 - intros q r Hq Hr Hlater.
   rewrite splice_block__cut_update with(n:=13120); try assumption; try nia.
   apply Hfuture; assumption.
Qed.
Lemma cut_frame__cut_update digits old new p e next value :
 (forall q, p-1<=q<next ->
  sublist (((p-1)*41+q)*40) (((p-1)*41+q)*40+40) new =
  sublist (((p-1)*41+q)*40) (((p-1)*41+q)*40+40) old) ->
 CutMaximum digits old p e next value ->
 CutMaximum digits new p e next value.
Proof.
 intros Hframe Hmax.
 unfold CutMaximum,max_value_of_subset,max_object_of_subset in *.
 destruct Hmax as [v [[Hv Hub] Heq]]. exists v. split; [split|exact Heq].
 - destruct Hv as [Hz|[q[Hq Hv]]]; [left; exact Hz|].
   right. exists q. split; [exact Hq|].
   rewrite Hframe by exact Hq. exact Hv.
 - intros b [Hz|[q[Hq Hb]]].
   + apply Hub. left. exact Hz.
   + apply Hub. right. exists q. split; [exact Hq|].
     rewrite Hframe in Hb by exact Hq. exact Hb.
Qed.
Lemma cut_splice__cut_update digits old acc p e next value :
  1<=p<=7 -> p<=e<=40 -> next<=e+1 ->
  Zlength(sublist 0 ((p*41+e)*40) old)=(p*41+e)*40 ->
  Zlength acc=40 ->
  Zlength(sublist ((p*41+e)*40+40) 13120 old)=13120-(p*41+e)*40-40 ->
  CutMaximum digits old p e next value ->
  CutMaximum digits
   (sublist 0 ((p*41+e)*40) old ++ acc ++
    sublist ((p*41+e)*40+40) 13120 old) p e next value.
Proof.
 intros Hp He Hnext Hpre Hacc Hs Hmax.
 apply (cut_frame__cut_update digits old); [|exact Hmax].
 intros q Hq. apply splice_block__cut_update with(n:=13120);
 try assumption; nia.
Qed.
Lemma update_state__cut_update digits old block n p e j candidate :
  1<=p<=7 -> p<=e<=40 -> p-1<=j<e ->
  Zlength(sublist 0 ((p*41+e)*40) old)=(p*41+e)*40 ->
  Zlength block=40 ->
  Zlength(sublist ((p*41+e)*40+40) 13120 old)=13120-(p*41+e)*40-40 ->
  Forall(Z.le 0) old -> Forall(Z.ge 9) old ->
  Forall(Z.le 0) block -> Forall(Z.ge 9) block ->
  ProductTableProgress digits old n p e ->
  CutMaximum digits old p e j (BigValue(sublist ((p*41+e)*40) ((p*41+e)*40+40) old)) ->
  candidate=BigValue(sublist (((p-1)*41+j)*40) (((p-1)*41+j)*40+40) old)*DecimalSlice digits j e ->
  BigValue block=Z.max (BigValue(sublist ((p*41+e)*40) ((p*41+e)*40+40) old)) candidate ->
  let new := sublist 0 ((p*41+e)*40) old ++ block ++ sublist ((p*41+e)*40+40) 13120 old in
  Forall(Z.le 0) new /\ Forall(Z.ge 9) new /\
  ProductTableProgress digits new n p e /\
  CutMaximum digits new p e (j+1)
    (BigValue(sublist ((p*41+e)*40) ((p*41+e)*40+40) new)).
Proof.
 intros Hp He Hj Hpre Hblock Hs Flo Fhi Blo Bhi Hprogress Hcut Hcandidate Hnew.
 cbn zeta. split.
 - apply Forall_app. split; [apply forall_sublist__cut_update;exact Flo|].
   apply Forall_app. split; [exact Blo|apply forall_sublist__cut_update;exact Flo].
 - split.
   + apply Forall_app. split; [apply forall_sublist__cut_update;exact Fhi|].
     apply Forall_app. split; [exact Bhi|apply forall_sublist__cut_update;exact Fhi].
   + split.
     * eapply progress_splice__cut_update; eauto.
     * rewrite splice_current__cut_update with(n:=13120) by (try assumption;nia).
       rewrite Hnew.
       apply cut_splice__cut_update; try assumption; try lia.
       eapply cut_max_extend__cut_update; eauto; lia.
Qed.
Lemma slice_empty__final_result ds lo :
 DecimalSlice ds lo lo = 0.
Proof.
 unfold DecimalSlice, sum_range.
 replace (lo-1+1) with lo by lia.
 apply sum_Z_range_empty; lia.
Qed.
Lemma decimal_slice_append__final_result ds lo hi :
 0 <= lo <= hi ->
 DecimalSlice ds lo (hi+1) =
 10 * DecimalSlice ds lo hi + Znth hi ds 0.
Proof.
 intros Hrange. unfold DecimalSlice, sum_range.
 replace (hi+1-1) with hi by lia.
 replace (hi-1+1) with hi by lia.
 rewrite sum_Z_range_extend_right by lia.
 replace (hi-hi) with 0 by lia. cbn [Z.pow]. rewrite Z.mul_1_r.
 f_equal.
 rewrite <- sum_Z_range_factor_l.
 apply sum_Z_range_ext. intros i Hi.
 replace (hi-i) with (Z.succ (hi-1-i)) by lia.
 rewrite Z.pow_succ_r by lia. ring.
Qed.
Lemma decimal_slice_bound__final_result ds lo hi :
 Forall (fun x => 0<=x<=9) ds ->
 0<=lo<=hi -> hi<=Zlength ds ->
 0<=DecimalSlice ds lo hi<10^(hi-lo).
Proof.
 intros Hd.
 assert (H : forall m:nat, forall lo hi,
   0<=lo<=hi -> hi<=Zlength ds -> hi-lo=Z.of_nat m ->
   0<=DecimalSlice ds lo hi<10^(hi-lo)).
 { induction m as [ | m IH]; intros l h Hlh Hlen Hdiff.
   - assert(h=l) by lia. subst h. rewrite slice_empty__final_result.
     replace (l-l) with 0 by lia. cbn; lia.
   - assert (Hprev:0<=DecimalSlice ds l (h-1)<10^(h-1-l)).
     { eapply IH; try lia. }
     assert (Hdlast:0<=Znth (h-1) ds 0<=9).
     { apply Forall_Znth; auto; lia. }
     pose proof (decimal_slice_append__final_result ds l (h-1) ltac:(lia)) as E.
     replace (h-1+1) with h in E by lia. rewrite E.
     assert(Hpow:10^(h-l)=10*10^(h-1-l)).
     { replace (h-l) with (Z.succ(h-1-l)) by lia.
       rewrite Z.pow_succ_r by lia. reflexivity. }
     rewrite Hpow. nia. }
 intros Hlh Hlen.
 eapply (H (Z.to_nat(hi-lo))); lia.
Qed.
Lemma range_cons__final_result s e :
 s<e -> Zrange s e = s::Zrange (s+1) e.
Proof.
 intros H. unfold Zrange.
 replace(e-s) with (Z.succ(e-(s+1))) by lia.
 rewrite Z2Nat.inj_succ by lia. reflexivity.
Qed.
Lemma product_range_bound__final_result ds cuts start finish :
 Forall (fun x => 0<=x<=9) ds ->
 start<=finish ->
 (forall i, start<=i<finish ->
   0<=Znth i cuts 0<Znth(i+1) cuts 0 /\
   Znth(i+1) cuts 0<=Znth finish cuts 0) ->
 Znth finish cuts 0<=Zlength ds ->
 0<=fold_right Z.mul 1
  (map (fun i=>DecimalSlice ds (Znth i cuts 0) (Znth(i+1) cuts 0))
       (Zrange start finish))
 <=10^(Znth finish cuts 0-Znth start cuts 0).
Proof.
 intros Hd.
 assert (H : forall m:nat, forall s e,
 s<=e -> e-s=Z.of_nat m ->
 (forall i,s<=i<e ->
   0<=Znth i cuts 0<Znth(i+1) cuts 0 /\
   Znth(i+1) cuts 0<=Znth e cuts 0) ->
 Znth e cuts 0<=Zlength ds ->
 0<=fold_right Z.mul 1
  (map (fun i=>DecimalSlice ds (Znth i cuts 0) (Znth(i+1) cuts 0))
    (Zrange s e))<=10^(Znth e cuts 0-Znth s cuts 0)).
 { induction m as [ | m IH]; intros s e Hse Hdiff Hcuts Hlen.
   - assert(e=s) by lia. subst e.
     unfold Zrange. replace(s-s) with 0 by lia. cbn. lia.
   - rewrite range_cons__final_result by lia. cbn [map fold_right].
     pose proof (Hcuts s ltac:(lia)) as [Hfirst Hlast].
     pose proof (decimal_slice_bound__final_result ds
       (Znth s cuts 0) (Znth(s+1) cuts 0) Hd ltac:(lia) ltac:(lia)) as Hhead.
     pose proof (IH (s+1) e ltac:(lia) ltac:(lia)
       ltac:(intros;apply Hcuts;lia) Hlen) as Htail.
     assert(Horder:Znth(s+1) cuts 0<=Znth e cuts 0) by lia.
     assert(Hpow:10^(Znth e cuts 0-Znth s cuts 0)=
       10^(Znth(s+1) cuts 0-Znth s cuts 0)*
       10^(Znth e cuts 0-Znth(s+1) cuts 0)).
     { rewrite <- Z.pow_add_r by lia. f_equal;lia. }
     rewrite Hpow. nia. }
 intros Hse Hcuts Hlen.
 eapply (H (Z.to_nat(finish-start))); try eassumption.
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma partition_product_bound__final_result ds p e v :
 Forall (fun x=>0<=x<=9) ds ->
 0<=p -> 0<=e<=Zlength ds ->
 PartitionProduct ds p e v -> 0<=v<=10^e.
Proof.
 intros Hd Hp He [cuts [Hlen [Hfirst [Hlast [Hcuts Hv]]]]].
 subst v.
 pose proof (product_range_bound__final_result ds cuts 0 p Hd
  ltac:(lia) ltac:(intros i Hi;rewrite Hlast;pose proof (Hcuts i Hi);lia)
  ltac:(rewrite Hlast;lia)) as H.
 rewrite Hlast,Hfirst,Z.sub_0_r in H. exact H.
Qed.
Lemma legal_cuts__final_result p e :
 1<=p<=7 -> p<=e -> exists cuts:list Z,
 Zlength cuts=p+1 /\ Znth 0 cuts 0=0 /\ Znth p cuts 0=e /\
 (forall i, 0<=i<p -> 0<=Znth i cuts 0 /\ Znth i cuts 0<Znth(i+1) cuts 0 /\ Znth(i+1) cuts 0<=e).
Proof.
 intros Hp He.
 assert (p=1 \/ p=2 \/ p=3 \/ p=4 \/ p=5 \/ p=6 \/ p=7) as Hcases by lia.
 destruct Hcases as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]].
 - exists [0;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0) as H by lia; subst i; [ change (0 <= 0 /\ 0 < e /\ e <= e); lia ].
 - exists [0;1;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1) as H by lia; destruct H as [-> | ->]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < e /\ e <= e); lia ].
 - exists [0;1;2;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1 \/ i=2) as H by lia; destruct H as [-> | [-> | ->]]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < 2 /\ 2 <= e); lia | change (0 <= 2 /\ 2 < e /\ e <= e); lia ].
 - exists [0;1;2;3;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1 \/ i=2 \/ i=3) as H by lia; destruct H as [-> | [-> | [-> | ->]]]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < 2 /\ 2 <= e); lia | change (0 <= 2 /\ 2 < 3 /\ 3 <= e); lia | change (0 <= 3 /\ 3 < e /\ e <= e); lia ].
 - exists [0;1;2;3;4;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4) as H by lia; destruct H as [-> | [-> | [-> | [-> | ->]]]]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < 2 /\ 2 <= e); lia | change (0 <= 2 /\ 2 < 3 /\ 3 <= e); lia | change (0 <= 3 /\ 3 < 4 /\ 4 <= e); lia | change (0 <= 4 /\ 4 < e /\ e <= e); lia ].
 - exists [0;1;2;3;4;5;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5) as H by lia; destruct H as [-> | [-> | [-> | [-> | [-> | ->]]]]]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < 2 /\ 2 <= e); lia | change (0 <= 2 /\ 2 < 3 /\ 3 <= e); lia | change (0 <= 3 /\ 3 < 4 /\ 4 <= e); lia | change (0 <= 4 /\ 4 < 5 /\ 5 <= e); lia | change (0 <= 5 /\ 5 < e /\ e <= e); lia ].
 - exists [0;1;2;3;4;5;6;e]. split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros i Hi; assert (i=0 \/ i=1 \/ i=2 \/ i=3 \/ i=4 \/ i=5 \/ i=6) as H by lia; destruct H as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; [ change (0 <= 0 /\ 0 < 1 /\ 1 <= e); lia | change (0 <= 1 /\ 1 < 2 /\ 2 <= e); lia | change (0 <= 2 /\ 2 < 3 /\ 3 <= e); lia | change (0 <= 3 /\ 3 < 4 /\ 4 <= e); lia | change (0 <= 4 /\ 4 < 5 /\ 5 <= e); lia | change (0 <= 5 /\ 5 < 6 /\ 6 <= e); lia | change (0 <= 6 /\ 6 < e /\ e <= e); lia ].
Qed.
Lemma prefix_maximum_attained__final_result ds p e v :
 1<=p<=7 -> p<=e<=Zlength ds ->
 Forall (fun x=>0<=x<=9) ds -> PrefixMaximum ds p e v -> MaximumProduct ds p e v.
Proof.
 intros Hp He Hd [a [[Ha Hmax] Hav]]. subst v.
 destruct Ha as [Ha | Ha].
 - subst a.
   destruct (legal_cuts__final_result p e Hp ltac:(lia)) as [cuts [Hl [Hfirst [Hlast Hcuts]]]].
   set (w:=fold_right Z.mul 1 (map (fun i=>DecimalSlice ds (Znth i cuts 0) (Znth(i+1) cuts 0)) (Zrange 0 p))).
   assert (Hw:PartitionProduct ds p e w).
   { exists cuts. split; [exact Hl|]. split; [exact Hfirst|]. split; [exact Hlast|]. split; [exact Hcuts|reflexivity]. }
   pose proof (partition_product_bound__final_result ds p e w Hd ltac:(lia) ltac:(lia) Hw) as Hb.
   pose proof (Hmax w (or_intror Hw)) as Hle.
   assert (w=0) by lia.
   unfold MaximumProduct, max_value_of_subset, max_object_of_subset.
   exists w. split; [split;[exact Hw | intros b Hb'; specialize (Hmax b (or_intror Hb')); lia] | auto].
 - unfold MaximumProduct, max_value_of_subset, max_object_of_subset.
   exists a. split; [split;[exact Ha | intros b Hb;apply Hmax;right;exact Hb] | reflexivity].
Qed.
Lemma first_skip_forall__final_result (P:Z->Prop) n : forall l,
 Forall P l -> Forall P (firstn n l) /\ Forall P (skipn n l).
Proof.
 induction n as [|n IH]; intros l H; simpl.
 - split; [constructor|exact H].
 - destruct l as [|a l]; simpl; [split;constructor|].
   inversion H as [|a' l' Ha Hl]; subst.
   destruct (IH l Hl) as [Hfirst Hskip].
   split; [constructor;auto|exact Hskip].
Qed.
Lemma forall_sublist__final_result (P:Z->Prop) l lo hi :
 Forall P l -> Forall P (sublist lo hi l).
Proof.
 intros H. unfold sublist.
 apply (proj2 (first_skip_forall__final_result P (Z.to_nat lo) _
   (proj1 (first_skip_forall__final_result P (Z.to_nat hi) l H)))).
Qed.
Lemma zero_prefix_update__table_initialization l t :
  0 <= t -> Forall (eq 0) (sublist 0 t l) ->
  Forall (eq 0) (sublist 0 (t+1) (replace_Znth t 0 l)).
Proof.
  intros Ht Hz.
  destruct (Z_lt_ge_dec t (Zlength l)) as [Hin|Hout].
  - apply (proj2 (Forall_Znth _ 0 _)). intros i Hi.
    rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
    rewrite Znth_sublist0 by lia.
    destruct (Z.eq_dec i t) as [->|Hne].
    + rewrite Znth_replace_Znth_Same by lia. reflexivity.
    + rewrite Znth_replace_Znth_Diff by lia.
      pose proof (proj1 (Forall_Znth _ 0 _) Hz i ltac:(rewrite Zlength_sublist; lia)).
      rewrite Znth_sublist0 in H by lia. exact H.
  - rewrite replace_Znth_nothing by lia.
    unfold sublist in *. simpl in *.
    rewrite firstn_all2 in Hz by (rewrite Zlength_correct in Hout; lia).
    rewrite firstn_all2 by (rewrite Zlength_correct in Hout; lia). exact Hz.
Qed.
Lemma zero_partition__table_initialization digits e v :
  PartitionProduct digits 0 e v <-> e=0 /\ v=1.
Proof.
  unfold PartitionProduct. split.
  - intros [cuts [Hlen [Hfirst [Hlast [Hinc Hv]]]]].
    simpl in Hv. split; [congruence|exact Hv].
  - intros [-> ->]. exists [0].
    repeat split; simpl; try lia.
Qed.
Lemma zero_maximum__table_initialization digits e :
  PrefixMaximum digits 0 e (if e =? 0 then 1 else 0).
Proof.
  unfold PrefixMaximum, max_value_of_subset, max_object_of_subset.
  destruct (e =? 0) eqn:E.
  - apply Z.eqb_eq in E. subst e. exists 1.
    split; [split|reflexivity].
    + right. apply zero_partition__table_initialization. auto.
    + intros b [->|H]; [lia|]. apply zero_partition__table_initialization in H. lia.
  - apply Z.eqb_neq in E. exists 0.
    split; [split|reflexivity].
    + left. reflexivity.
    + intros b [->|H]; [lia|]. apply zero_partition__table_initialization in H. tauto.
Qed.
Lemma unit_nth__table_initialization l i :
  Zlength l=13120 -> Forall (eq 0) l -> 0<=i<13120 ->
  Znth i (replace_Znth 0 1 l) 0 = if i =? 0 then 1 else 0.
Proof.
 intros Hl Hz Hi. destruct (i=?0) eqn:E.
 - apply Z.eqb_eq in E. subst i. apply Znth_replace_Znth_Same. lia.
 - apply Z.eqb_neq in E. rewrite Znth_replace_Znth_Diff by lia.
   symmetry. exact (proj1 (Forall_Znth _ 0 _) Hz i ltac:(lia)).
Qed.
Lemma unit_block__table_initialization l slot :
 Zlength l=13120 -> Forall (eq 0) l -> 0<=slot -> slot+40<=13120 ->
 BigValue (sublist slot (slot+40) (replace_Znth 0 1 l)) =
 if slot =? 0 then 1 else 0.
Proof.
 intros Hl Hz Hslot Hbound. unfold BigValue,sum_range.
 rewrite Zlength_sublist by (rewrite Zlength_replace_Znth;lia).
 replace (slot+40-slot-1+1) with 40 by lia.
 assert (Hlookup : forall i, 0<=i<40 ->
   Znth i (sublist slot (slot+40) (replace_Znth 0 1 l)) 0 =
   if slot+i=?0 then 1 else 0).
 { intros i Hi. rewrite Znth_sublist by lia. rewrite Z.add_comm.
   apply unit_nth__table_initialization; auto; lia. }
 destruct (slot=?0) eqn:E.
 - apply Z.eqb_eq in E. subst slot.
   rewrite sum_Z_range_cons by lia.
   rewrite Hlookup by lia.
   replace ((if 0+0=?0 then 1 else 0)*10^0) with 1 by reflexivity.
   rewrite sum_Z_range_eq_zero.
   + lia.
   + intros i Hi. rewrite Hlookup by lia.
     assert ((0+i=?0)=false) as -> by (apply Z.eqb_neq;lia). ring.
 - apply Z.eqb_neq in E. apply sum_Z_range_eq_zero.
   intros i Hi. rewrite Hlookup by lia.
   assert ((slot+i=?0)=false) as -> by (apply Z.eqb_neq;lia). ring.
Qed.
Lemma seed_table_progress__table_initialization digits l n :
 Zlength l=13120 -> Forall (eq 0) l -> 6<=n<=40 ->
 ProductTableProgress digits (replace_Znth 0 1 l) n 1 0 /\
 Forall (Z.le 0) (replace_Znth 0 1 l) /\
 Forall (Z.ge 9) (replace_Znth 0 1 l).
Proof.
 intros Hl Hz Hn.
 assert (Hd:forall i, 0<=i<Zlength (replace_Znth 0 1 l) ->
   0<=Znth i (replace_Znth 0 1 l) 0<=9).
 { intros i Hi. rewrite Zlength_replace_Znth in Hi.
   rewrite unit_nth__table_initialization by (auto;lia).
   destruct (i=?0); lia. }
 split.
 - unfold ProductTableProgress. split.
   + intros p e Hp He Hen Hbefore.
     assert (p=0) by lia. subst p.
     replace ((0*41+e)*40+40) with (e*40+40) by ring.
     replace ((0*41+e)*40) with (e*40) by ring.
     rewrite unit_block__table_initialization by (auto;nia).
     replace (e*40=?0) with (e=?0) by
       (destruct (e*40=?0) eqn:E;destruct(e=?0) eqn:F;auto;
        apply Z.eqb_eq in E || apply Z.eqb_neq in E;
        apply Z.eqb_eq in F || apply Z.eqb_neq in F;nia).
     apply zero_maximum__table_initialization.
   + intros p e Hp He Hafter.
     rewrite unit_block__table_initialization by (auto;nia).
     assert ((((p*41+e)*40)=?0)=false) as -> by (apply Z.eqb_neq;nia).
     reflexivity.
 - split; apply (proj2 (Forall_Znth _ 0 _)); intros i Hi;
   specialize (Hd i Hi); lia.
Qed.
Lemma forall_sublist__candidate_frames (P:Z->Prop) l lo hi :
 Forall P l -> Forall P (sublist lo hi l).
Proof.
 intros H. unfold sublist.
 pose proof H as Hfirst.
 rewrite <- (firstn_skipn (Z.to_nat hi) l) in Hfirst.
 apply Forall_app in Hfirst. destruct Hfirst as [Hfirst _].
 rewrite <- (firstn_skipn (Z.to_nat lo) (firstn (Z.to_nat hi) l)) in Hfirst.
 apply Forall_app in Hfirst. exact (proj2 Hfirst).
Qed.
Lemma zero_value__candidate_frames l :
 Forall (eq 0) l -> BigValue l=0.
Proof.
 intros H. unfold BigValue, sum_range.
 replace (Zlength l-1+1) with (Zlength l) by lia.
 transitivity (Sum.sum (fun i:Z=>0<=i<Zlength l) (fun _=>0)).
 2: apply Sum.sum_zero.
 apply Sum.sum_ext. intros i Hi.
 assert (Hval:Znth i l 0=0).
 { apply Forall_forall with (x:=Znth i l 0) in H.
   - symmetry. exact H.
   - unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia. }
 rewrite Hval. ring.
Qed.
Lemma empty_slice__candidate_frames l i : DecimalSlice l i i=0.
Proof.
 unfold DecimalSlice, sum_range.
 replace (i-1+1) with i by lia. apply sum_Z_range_empty. lia.
Qed.
Lemma suffix_length__candidate_frames (l:list Z) off :
 0<=off<13120 ->
 Zlength (sublist off 13120 l)=13120-off ->
 13120<=Zlength l.
Proof.
 intros Ho Hlen. rewrite Zlength_sublist' in Hlen.
 pose proof (Nat.le_min_r (Z.to_nat 13120) (length l)).
 rewrite Zlength_correct. lia.
Qed.
Lemma progress_clip__candidate_frames digits table n pieces endpoint :
 ProductTableProgress digits table n pieces endpoint ->
 ProductTableProgress digits (sublist 0 13120 table) n pieces endpoint.
Proof.
 intros [Hdone Hzero]. split.
 - intros p e Hp He Hn Hwhere.
   rewrite Zsublist_Zsublist0 by lia. eapply Hdone; eauto.
 - intros p e Hp He Hwhere.
   rewrite Zsublist_Zsublist0 by lia. eapply Hzero; eauto.
Qed.
Lemma max_transport__candidate_frames (P Q:Z->Prop) v :
 (forall x, P x <-> Q x) ->
 max_value_of_subset Z.le P (fun x=>x) v ->
 max_value_of_subset Z.le Q (fun x=>x) v.
Proof.
 intros He [x [[Hx Hmax] Hv]].
 exists x. split; [split|exact Hv].
 - apply (proj1 (He x)). exact Hx.
 - intros y Hy. apply Hmax. apply (proj2 (He y)). exact Hy.
Qed.
Lemma cut_clip__candidate_frames digits table pieces endpoint next v :
 1<=pieces<=7 -> next<=40 ->
 CutMaximum digits table pieces endpoint next v ->
 CutMaximum digits (sublist 0 13120 table) pieces endpoint next v.
Proof.
 intros Hp Hnext H. unfold CutMaximum in *.
 eapply max_transport__candidate_frames; [|exact H].
 intros x. split; intros [Hz|[j [Hj Hval]]].
 - left. exact Hz.
 - right. exists j. split; [exact Hj|].
   rewrite Zsublist_Zsublist0 by lia. exact Hval.
 - left. exact Hz.
 - right. exists j. split; [exact Hj|].
   rewrite Zsublist_Zsublist0 in Hval by lia. exact Hval.
Qed.
Lemma digit_bound__comparison (l:list Z) i :
 Forall (Z.le 0) l -> Forall (Z.ge 9) l ->
 0<=i<Zlength l -> 0<=Znth i l 0<=9.
Proof.
 intros F G Hi.
 assert(Hin:In (Znth i l 0) l).
 { unfold Znth. apply nth_In. apply Nat2Z.inj_lt.
   rewrite Z2Nat.id by lia. rewrite Zlength_correct in Hi. lia. }
 rewrite Forall_forall in F,G. specialize(F _ Hin). specialize(G _ Hin). lia.
Qed.
Lemma prefix_bound__comparison (l:list Z) :
 Forall (Z.le 0) l -> Forall (Z.ge 9) l ->
 forall m, 0<=m -> m<=Zlength l ->
 0<=Sum.sum (fun i:Z=>0<=i<m) (fun i=>Znth i l 0*10^i)<10^m.
Proof.
 intros F G m Hm Hl.
 remember (Z.to_nat m) as count eqn:E.
 assert(He:m=Z.of_nat count) by (subst count; rewrite Z2Nat.id by lia; reflexivity).
 subst m. clear E.
 revert Hl. induction count as [|count IH]; intros Hl.
 - cbn [Z.of_nat]. rewrite sum_Z_range_empty by lia. simpl. lia.
 - rewrite Nat2Z.inj_succ.
   replace (Z.succ (Z.of_nat count)) with (Z.of_nat count+1) by lia.
   rewrite sum_Z_range_extend_right by lia.
   specialize(IH ltac:(lia)).
   pose proof(digit_bound__comparison l (Z.of_nat count) F G ltac:(lia)) as Hd.
   rewrite Z.pow_add_r by lia. cbn [Z.pow_pos Z.pow].
   pose proof(Z.pow_pos_nonneg 10 (Z.of_nat count) ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma suffix_nth__comparison (la lb:list Z) t i :
 Zlength la=40 -> Zlength lb=40 -> 0<=t+1<=40 ->
 sublist (t+1) 40 la=sublist(t+1)40 lb ->
 t<i<40 -> Znth i la 0=Znth i lb 0.
Proof.
 intros Ha Hb Ht Hs Hi.
 pose proof(f_equal (fun l=>Znth (i-(t+1)) l 0) Hs) as H.
 cbn beta in H.
 rewrite !Znth_sublist in H by lia.
 replace (i-(t+1)+(t+1)) with i in H by lia. exact H.
Qed.
Lemma suffix_step__comparison (la lb:list Z) t :
 Zlength la=40 -> Zlength lb=40 -> 0<=t<40 ->
 sublist(t+1)40 la=sublist(t+1)40 lb ->
 Znth t la 0=Znth t lb 0 ->
 sublist t 40 la=sublist t 40 lb.
Proof.
 intros Ha Hb Ht Hs He.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite !Zlength_sublist by lia. reflexivity.
 - intros i Hi. rewrite Zlength_sublist in Hi by lia.
   rewrite !Znth_sublist by lia.
   destruct(Z.eq_dec i 0).
   + subst i. rewrite Z.add_0_l. exact He.
   + apply (suffix_nth__comparison la lb t (i+t)); auto; lia.
Qed.
Lemma compare_prefix__comparison (la lb:list Z) t :
 Zlength la=40 -> Zlength lb=40 ->
 Forall (Z.le 0) la -> Forall (Z.ge 9) la ->
 Forall (Z.le 0) lb -> Forall (Z.ge 9) lb ->
 0<=t<40 -> sublist(t+1)40 la=sublist(t+1)40 lb ->
 Znth t la 0 < Znth t lb 0 ->
 forall m, 0<=m -> t<m<=40 ->
 Sum.sum (fun i:Z=>0<=i<m) (fun i=>Znth i la 0*10^i) <
 Sum.sum (fun i:Z=>0<=i<m) (fun i=>Znth i lb 0*10^i).
Proof.
 intros Ha Hb Fa Ga Fb Gb Ht Hs Hd m Hm Hrange.
 remember (Z.to_nat m) as count eqn:E.
 assert(He:m=Z.of_nat count) by (subst count; rewrite Z2Nat.id by lia; reflexivity).
 subst m. clear E.
 revert Hrange. induction count as [|count IH]; intros Hrange.
 - cbn [Z.of_nat] in Hrange. lia.
 - rewrite Nat2Z.inj_succ in *.
   replace (Z.succ (Z.of_nat count)) with (Z.of_nat count+1) in * by lia.
   rewrite !sum_Z_range_extend_right by lia.
   destruct(Z.eq_dec (Z.of_nat count) t).
   + rewrite e in *.
     pose proof(prefix_bound__comparison la Fa Ga t ltac:(lia) ltac:(lia)).
     pose proof(prefix_bound__comparison lb Fb Gb t ltac:(lia) ltac:(lia)).
     pose proof(Z.pow_pos_nonneg 10 t ltac:(lia) ltac:(lia)). nia.
   + assert(He:Znth (Z.of_nat count) la 0=Znth (Z.of_nat count) lb 0).
     { apply (suffix_nth__comparison la lb t (Z.of_nat count)); auto; lia. }
     rewrite He. specialize(IH ltac:(lia)). lia.
Qed.
Lemma compare_value__comparison (la lb:list Z) t :
 Zlength la=40 -> Zlength lb=40 ->
 Forall (Z.le 0) la -> Forall (Z.ge 9) la ->
 Forall (Z.le 0) lb -> Forall (Z.ge 9) lb ->
 0<=t<40 -> sublist(t+1)40 la=sublist(t+1)40 lb ->
 Znth t la 0 < Znth t lb 0 -> BigValue la<BigValue lb.
Proof.
 intros Ha Hb Fa Ga Fb Gb Ht Hs Hd.
 unfold BigValue,sum_range. rewrite Ha,Hb.
 replace (40-1+1) with 40 by lia.
 apply (compare_prefix__comparison la lb t Ha Hb Fa Ga Fb Gb Ht Hs Hd); lia.
Qed.
Lemma zero_prefix_update_nat__buffers : forall l n,
  Forall (Z.eq 0) (firstn n l) ->
  Forall (Z.eq 0) (firstn (S n) (replace_nth n l 0)).
Proof.
  induction l as [|a l IH]; intros [|n] H; simpl in *; auto.
  - constructor; [reflexivity|constructor].
  - inversion H; subst. constructor; auto.
Qed.
Lemma zero_prefix_update__buffers : forall l t,
  0 <= t -> Forall (Z.eq 0) (sublist 0 t l) ->
  Forall (Z.eq 0) (sublist 0 (t+1) (replace_Znth t 0 l)).
Proof.
  intros l t Ht H.
  unfold sublist, replace_Znth in *. simpl in *.
  replace (Z.to_nat (t+1)) with (S (Z.to_nat t)) by lia.
  apply zero_prefix_update_nat__buffers. exact H.
Qed.
Lemma copy_prefix_update_nat__buffers : forall n l input,
  (n < length l)%nat -> (n < length input)%nat ->
  firstn n l = firstn n input ->
  firstn (S n) (replace_nth n l (nth n input 0)) = firstn (S n) input.
Proof.
  induction n as [|n IH]; intros [|a l] [|b input] Hl Hi H; simpl in *; try lia.
  - reflexivity.
  - injection H as Hab Htail. subst b.
    f_equal. apply IH; auto; lia.
Qed.
Lemma copy_prefix_update__buffers : forall t l input,
  0 <= t < Zlength l -> t < Zlength input ->
  sublist 0 t l = sublist 0 t input ->
  sublist 0 (t+1) (replace_Znth t (Znth t input 0) l) = sublist 0 (t+1) input.
Proof.
  intros t l input Hl Hi H.
  unfold sublist, replace_Znth, Znth in *. simpl in *.
  replace (Z.to_nat (t+1)) with (S (Z.to_nat t)) by lia.
  apply copy_prefix_update_nat__buffers; auto; rewrite Zlength_correct in *; lia.
Qed.
Lemma forall_nth_default__append_arithmetic {A : Type} (P : A -> Prop) l d :
  P d -> Forall P l -> forall index, P (nth index l d).
Proof.
  intros Hd Hl. induction Hl as [|a l Ha Hl IH]; intros [|index]; simpl; auto.
Qed.
Lemma limb_bounds__append_arithmetic l index :
  Forall (Z.le 0) l -> Forall (Z.ge 9) l ->
  0 <= Znth index l 0 <= 9.
Proof.
  intros Hl Hu. unfold Znth.
  pose proof (forall_nth_default__append_arithmetic (Z.le 0) l 0 ltac:(lia) Hl (Z.to_nat index)) as Hlow.
  pose proof (forall_nth_default__append_arithmetic (Z.ge 9) l 0 ltac:(lia) Hu (Z.to_nat index)) as Hhigh.
  lia.
Qed.
Lemma forall_firstn__append_arithmetic {A : Type} (P : A -> Prop) l :
  Forall P l -> forall count, Forall P (firstn count l).
Proof.
  intros Hl. induction Hl; intros [|count]; simpl; constructor; auto.
Qed.
Lemma forall_skipn__append_arithmetic {A : Type} (P : A -> Prop) l :
  Forall P l -> forall count, Forall P (skipn count l).
Proof.
  intros Hl. induction Hl; intros [|count]; simpl; auto; constructor.
Qed.
Lemma forall_sublist__append_arithmetic {A : Type} (P : A -> Prop) l lo hi :
  Forall P l -> Forall P (sublist lo hi l).
Proof.
  intros H. unfold sublist.
  apply forall_skipn__append_arithmetic.
  apply forall_firstn__append_arithmetic. exact H.
Qed.


Lemma p1018_chunk_length__cut_update {A B : Type}
    (f : A -> list B) (chunks : list A) (width : Z) :
  Forall (fun chunk => Zlength (f chunk) = width) chunks ->
  Zlength (concat (map f chunks)) = Zlength chunks * width.
Proof.
  intros Hchunks; induction Hchunks.
  - reflexivity.
  - change (Zlength (f x ++ concat (map f l)) = Zlength (x :: l) * width).
    rewrite Zlength_app, H, IHHchunks, Zlength_cons. ring.
Qed.
Lemma p1018_chunk_context__cut_update {A B : Type}
    (f : A -> list B) (chunks : list A) (i width : Z) (default : A) :
  Forall (fun chunk => Zlength (f chunk) = width) chunks ->
  0 <= i < Zlength chunks ->
  exists prefix suffix,
    Zlength prefix = i * width /\
    Zlength suffix = (Zlength chunks - i - 1) * width /\
    concat (map f chunks) = prefix ++ f (Znth i chunks default) ++ suffix /\
    forall value : A,
      concat (map f (replace_Znth i value chunks)) = prefix ++ f value ++ suffix.
Proof.
  revert i. induction chunks as [|head tail IH]; intros i Hshape Hi.
  - change (0 <= i < 0) in Hi; lia.
  - apply Forall_cons_iff in Hshape. destruct Hshape as [Hhead Htail].
    rewrite Zlength_cons in Hi.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + exists [], (concat (map f tail)).
      rewrite Zlength_cons, (p1018_chunk_length__cut_update f tail width Htail).
      rewrite Znth0_cons.
      repeat split; try ring; reflexivity.
    + destruct (IH (i - 1) Htail ltac:(lia)) as [prefix [suffix [Hprefix [Hsuffix [Hflat Hupdate]]]]].
      exists (f head ++ prefix), suffix.
      rewrite Znth_cons by lia.
      split; [rewrite Zlength_app, Hhead, Hprefix; ring|].
      split; [rewrite Hsuffix, Zlength_cons; ring|].
      split.
      * change (f head ++ concat (map f tail) =
          (f head ++ prefix) ++ f (Znth (i-1) tail default) ++ suffix).
        rewrite Hflat, app_assoc. reflexivity.
      * intro value. rewrite replace_Znth_cons by lia.
        change (f head ++ concat (map f (replace_Znth (i-1) value tail)) =
          (f head ++ prefix) ++ f value ++ suffix).
        rewrite Hupdate, app_assoc. reflexivity.
Qed.
Lemma p1018_concat_planes__cut_update (cubes : list (list (list Z))) :
  concat (concat cubes) = concat (map (@concat Z) cubes).
Proof.
  induction cubes as [|plane cubes IH]; [reflexivity|].
  change (concat (plane ++ concat cubes) = concat plane ++ concat (map (@concat Z) cubes)).
  now rewrite concat_app, IH.
Qed.
Lemma p1018_rectangular_context__cut_update (cubes : list (list (list Z)))
    (p r : Z) (plane_default : list (list Z)) (row_default : list Z) :
  Zlength cubes = 8 ->
  (forall i, 0 <= i < 8 -> Zlength (Znth i cubes plane_default) = 41) ->
  (forall i j, 0 <= i < 8 -> 0 <= j < 41 ->
      Zlength (Znth j (Znth i cubes plane_default) row_default) = 40) ->
  0 <= p < 8 -> 0 <= r < 41 ->
  exists prefix suffix,
    Zlength prefix = (p*41+r)*40 /\
    Zlength suffix = 13120-(p*41+r)*40-40 /\
    concat (concat cubes) = prefix ++ Znth r (Znth p cubes plane_default) row_default ++ suffix /\
    forall value,
      concat (concat (replace_Znth p
        (replace_Znth r value (Znth p cubes plane_default)) cubes)) = prefix ++ value ++ suffix.
Proof.
  intros Hc Hp Hr Hpi Hri.
  assert (Hplane : Forall (fun plane => Zlength (concat plane) = 41*40) cubes).
  { apply (proj2 (Forall_Znth _ plane_default _)).
    intros i Hi. rewrite Hc in Hi.
    pose proof (Hp i Hi) as Hlen.
    assert (Hrows : Forall (fun row => Zlength row = 40) (Znth i cubes plane_default)).
    { apply (proj2 (Forall_Znth _ row_default _)).
      intros j Hj. apply Hr; lia. }
    pose proof (p1018_chunk_length__cut_update (fun row : list Z => row) _ 40 Hrows) as H.
    rewrite map_id in H. rewrite H, Hlen. reflexivity. }
  assert (Hrows : Forall (fun row => Zlength row = 40) (Znth p cubes plane_default)).
  { apply (proj2 (Forall_Znth _ row_default _)).
    intros j Hj. specialize (Hp p Hpi). apply Hr; lia. }
  destruct (p1018_chunk_context__cut_update (@concat Z) cubes p (41*40) plane_default
    Hplane ltac:(lia)) as [earlier [later [Hearly [Hlate [Hflat Hreplace]]]]].
  destruct (p1018_chunk_context__cut_update (fun row : list Z => row)
    (Znth p cubes plane_default) r 40 row_default Hrows ltac:(specialize (Hp p Hpi); lia))
    as [before [after [Hbefore [Hafter [Hrow Hrow_replace]]]]].
  rewrite map_id in Hrow.
  exists (earlier ++ before), (after ++ later).
  split; [rewrite Zlength_app, Hearly, Hbefore; lia|].
  split; [rewrite Zlength_app, Hafter, Hlate, Hc, (Hp p Hpi); lia|].
  split.
  - rewrite p1018_concat_planes__cut_update, Hflat, Hrow. now rewrite !app_assoc.
  - intro value. specialize (Hrow_replace value). rewrite map_id in Hrow_replace.
    rewrite p1018_concat_planes__cut_update, Hreplace, Hrow_replace.
    now rewrite !app_assoc.
Qed.
Lemma p1018_view_sublist__cut_update (before row after : list Z) :
  let lo := Zlength before in
  let hi := lo + Zlength row in
  let total := hi + Zlength after in
  sublist 0 lo (before ++ row ++ after) = before /\
  sublist lo hi (before ++ row ++ after) = row /\
  sublist hi total (before ++ row ++ after) = after.
Proof.
  cbn zeta. split; [apply sublist_app_exact1|].
  split.
  - rewrite (sublist_split_app_r _ _ (Zlength before)) by (try reflexivity; pose proof (Zlength_nonneg row); lia).
    replace (Zlength before - Zlength before) with 0 by lia.
    replace (Zlength before + Zlength row - Zlength before) with (Zlength row) by lia.
    apply sublist_app_exact1.
  - rewrite app_assoc.
    rewrite (sublist_split_app_r _ _ (Zlength (before ++ row))) by
      (try reflexivity; rewrite Zlength_app; pose proof (Zlength_nonneg after); lia).
    rewrite Zlength_app.
    replace (Zlength before + Zlength row - (Zlength before + Zlength row)) with 0 by lia.
    replace (Zlength before + Zlength row + Zlength after - (Zlength before + Zlength row))
      with (Zlength after) by lia.
    apply sublist_self. reflexivity.
Qed.
Lemma p1018_rectangular_flat_block__cut_update (cubes : list (list (list Z)))
    (p r : Z) (plane_default : list (list Z)) (row_default : list Z) :
  Zlength cubes = 8 ->
  (forall i, 0 <= i < 8 -> Zlength (Znth i cubes plane_default) = 41) ->
  (forall i j, 0 <= i < 8 -> 0 <= j < 41 ->
      Zlength (Znth j (Znth i cubes plane_default) row_default) = 40) ->
  0 <= p < 8 -> 0 <= r < 41 ->
  Zlength (concat (concat cubes)) = 13120 /\
  sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cubes)) =
    Znth r (Znth p cubes plane_default) row_default /\
  forall value,
    concat (concat (replace_Znth p
      (replace_Znth r value (Znth p cubes plane_default)) cubes)) =
    sublist 0 ((p*41+r)*40) (concat (concat cubes)) ++ value ++
    sublist ((p*41+r)*40+40) 13120 (concat (concat cubes)).
Proof.
  intros Hc Hp Hr Hpi Hri.
  destruct (p1018_rectangular_context__cut_update cubes p r plane_default row_default
    Hc Hp Hr Hpi Hri) as [before [after [Hbefore [Hafter [Hflat Hreplace]]]]].
  specialize (Hr p r Hpi Hri).
  destruct (p1018_view_sublist__cut_update before (Znth r (Znth p cubes plane_default) row_default) after)
    as [Hl [Hm Hh]].
  rewrite Hbefore, Hr in Hm, Hh. rewrite Hbefore in Hl.
  replace ((p * 41 + r) * 40 + 40 + Zlength after) with 13120 in Hh by lia.
  rewrite Hflat.
  split; [rewrite !Zlength_app; lia|].
  split; [exact Hm|].
  intro value. rewrite Hreplace, Hl, Hh. reflexivity.
Qed.
Lemma p1018_replace_width__cut_update {A : Type} (values : list A) i value :
  Zlength (replace_Znth i value values) = Zlength values.
Proof.
  unfold replace_Znth. generalize (Z.to_nat i) as n; clear i.
  induction values as [|x tail IH]; intros [|n]; simpl;
    try reflexivity.
  rewrite !Zlength_cons, IH. reflexivity.
Qed.
Lemma p1018_recover_old_shape__cut_update (cubes : list (list (list Z)))
    (p r : Z) (block : list Z) (plane_default : list (list Z)) (row_default : list Z) :
  let updated := replace_Znth p (replace_Znth r block (Znth p cubes plane_default)) cubes in
  0 <= p < 8 -> 0 <= r < 41 ->
  Zlength (Znth r (Znth p cubes plane_default) row_default) = 40 ->
  Zlength updated = 8 ->
  (forall i, 0 <= i < 8 -> Zlength (Znth i updated plane_default) = 41) ->
  (forall i j, 0 <= i < 8 -> 0 <= j < 41 ->
      Zlength (Znth j (Znth i updated plane_default) row_default) = 40) ->
  Zlength cubes = 8 /\
  (forall i, 0 <= i < 8 -> Zlength (Znth i cubes plane_default) = 41) /\
  (forall i j, 0 <= i < 8 -> 0 <= j < 41 ->
      Zlength (Znth j (Znth i cubes plane_default) row_default) = 40).
Proof.
  cbn zeta. intros Hp Hr Hold Hlen Hplane Hrow.
  rewrite p1018_replace_width__cut_update in Hlen.
  split; [exact Hlen|]. split.
  - intros i Hi. specialize (Hplane i Hi).
    destruct (Z.eq_dec i p) as [->|Hne].
    + rewrite Znth_replace_Znth_Same, p1018_replace_width__cut_update in Hplane by lia.
      exact Hplane.
    + rewrite Znth_replace_Znth_Diff in Hplane by lia. exact Hplane.
  - intros i j Hi Hj. specialize (Hrow i j Hi Hj).
    destruct (Z.eq_dec i p) as [->|Hne].
    + rewrite Znth_replace_Znth_Same in Hrow by lia.
      destruct (Z.eq_dec j r) as [->|Hjne]; [exact Hold|].
      pose proof (Hplane p Hp) as Hwidth.
      rewrite Znth_replace_Znth_Same, p1018_replace_width__cut_update in Hwidth by lia.
      rewrite Znth_replace_Znth_Diff in Hrow by lia. exact Hrow.
    + rewrite Znth_replace_Znth_Diff in Hrow by lia. exact Hrow.
Qed.
Lemma init_concat_width__table_init {A : Type} (rows : list (list A)) w :
  Forall (fun row => Zlength row = w) rows ->
  Zlength (concat rows) = Zlength rows * w.
Proof.
  intros H; induction H as [|row rows Hr Hrs IH].
  - rewrite !Zlength_nil; lia.
  - simpl concat. rewrite Zlength_app, Zlength_cons, Hr, IH. lia.
Qed.
Lemma init_forall_concat__table_init {A : Type} (P : A -> Prop) rows :
  Forall (Forall P) rows -> Forall P (concat rows).
Proof.
  intros H; induction H; simpl concat.
  - constructor.
  - apply Forall_app. auto.
Qed.
Lemma init_seed_flatten__table_init (cube : list (list (list Z))) dp dr :
  Zlength cube = 8 ->
  let updated := replace_Znth 0
    (replace_Znth 0 (replace_Znth 0 1 (Znth 0 (Znth 0 cube dp) dr)) (Znth 0 cube dp)) cube in
  Forall (fun plane => Zlength plane = 41 /\ Forall (fun row => Zlength row = 40) plane) updated ->
  Forall (fun plane => Zlength plane = 41 /\ Forall (fun row => Zlength row = 40) plane) cube /\
  concat (concat updated) = replace_Znth 0 1 (concat (concat cube)).
Proof.
  intros Hcount updated Hnew. unfold updated in Hnew |- *.
  destruct cube as [|plane rest]; [rewrite Zlength_nil in Hcount; lia|].
  rewrite !Znth0_cons in *.
  destruct plane as [|row rows].
  - cbn [replace_Znth replace_nth] in Hnew.
    inversion Hnew as [|a b [Hn Hw] Htail]; subst a b.
    rewrite Zlength_nil in Hn; lia.
  - rewrite !Znth0_cons in *.
    cbn [replace_Znth replace_nth] in Hnew |- *.
    inversion Hnew as [|a b [Hn Hw] Htail]; subst a b.
    inversion Hw as [|a b Hrow Hrows]; subst a b.
    rewrite Zlength_replace_Znth in Hrow.
    split.
    + constructor; [split; [rewrite Zlength_cons in *; lia|constructor; assumption]|assumption].
    + destruct row as [|d ds]; [rewrite Zlength_nil in Hrow; lia|].
      change (concat (((1::ds)::rows) ++ concat rest) =
        replace_nth 0%nat (concat (((d::ds)::rows) ++ concat rest)) 1).
      rewrite !concat_app. reflexivity.
Qed.
Lemma init_rectangular_size__table_init (cube : list (list (list Z))) :
  Zlength cube = 8 ->
  Forall (fun plane => Zlength plane = 41 /\ Forall (fun row => Zlength row = 40) plane) cube ->
  Zlength (concat (concat cube)) = 13120.
Proof.
  intros Hn Hshape.
  assert (Hplanes : Forall (fun plane => Zlength plane = 41) cube).
  { apply Forall_forall; intros plane Hin.
    exact (proj1 (proj1 (Forall_forall _ _) Hshape plane Hin)). }
  assert (Hrows : Forall (Forall (fun row => Zlength row = 40)) cube).
  { apply Forall_forall; intros plane Hin.
    exact (proj2 (proj1 (Forall_forall _ _) Hshape plane Hin)). }
  pose proof (init_concat_width__table_init cube 41 Hplanes) as Hl.
  rewrite init_concat_width__table_init with (w:=40).
  - lia.
  - apply init_forall_concat__table_init. exact Hrows.
Qed.
Lemma init_clear_rows__table_init (cube : list (list (list Z))) :
  Zlength cube = 8 ->
  Forall (fun plane => Zlength plane = 41 /\ Forall (fun row => Zlength row = 40) plane) cube ->
  ProductTableCleared cube 8 0 ->
  Forall (Forall (Forall (eq 0))) cube.
Proof.
  intros Hlen Hshape Hclear.
  apply Forall_forall; intros plane Hp.
  destruct (In_nth cube plane nil Hp) as [p [Hpl HpEq]].
  assert (Hplane : Znth (Z.of_nat p) cube nil = plane).
  { unfold Znth. rewrite Nat2Z.id. exact HpEq. }
  pose proof (proj1 (proj1 (Forall_forall _ _) Hshape plane Hp)) as Hplen.
  apply Forall_forall; intros row Hr.
  destruct (In_nth plane row nil Hr) as [r [Hrl HrEq]].
  assert (Hrow : Znth (Z.of_nat r) plane nil = row).
  { unfold Znth. rewrite Nat2Z.id. exact HrEq. }
  rewrite Zlength_correct in Hlen, Hplen.
  specialize (Hclear (Z.of_nat p) (Z.of_nat r) ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite Hplane, Hrow in Hclear. exact Hclear.
Qed.
Lemma cube_row_forall__candidate (P : Z -> Prop) cube p r dp dr :
  0 <= p < Zlength cube ->
  0 <= r < Zlength (Znth p cube dp) ->
  Forall P (concat (concat cube)) ->
  Forall P (Znth r (Znth p cube dp) dr).
Proof.
  intros Hp Hr Hall.
  apply Forall_forall; intros x Hx.
  apply (proj1 (Forall_forall _ _) Hall x).
  apply in_concat. exists (Znth r (Znth p cube dp) dr).
  split; [|exact Hx].
  apply in_concat. exists (Znth p cube dp).
  split; apply Znth_In_Zlength; assumption.
Qed.
Lemma concat_uniform_length__candidate {A : Type} (ls : list (list A)) w :
  Forall (fun row => Zlength row = w) ls ->
  Zlength (concat ls) = Zlength ls * w.
Proof.
  intros H; induction H as [|row rows Hrow Hrows IH].
  - rewrite !Zlength_nil; lia.
  - simpl concat. rewrite Zlength_app, Zlength_cons, Hrow, IH. lia.
Qed.
Lemma concat_uniform_block__candidate {A : Type} (ls : list (list A)) w i d :
  Forall (fun row => Zlength row = w) ls ->
  0 <= w -> 0 <= i < Zlength ls ->
  sublist (i*w) (i*w+w) (concat ls) = Znth i ls d.
Proof.
  intros H Hw. revert i.
  induction H as [|row rows Hrow Hrows IH]; intros i Hi.
  - rewrite Zlength_nil in Hi; lia.
  - rewrite Zlength_cons in Hi. simpl concat.
    destruct (Z.eq_dec i 0) as [->|Hnz].
    + rewrite Znth0_cons. replace (0*w+w) with (Zlength row) by lia.
      apply sublist_app_exact1.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ w row (concat rows)) by (try assumption; nia).
      replace (i*w-w) with ((i-1)*w) by ring.
      replace (i*w+w-w) with ((i-1)*w+w) by ring.
      apply IH. lia.
Qed.
Lemma cube_row_block__candidate (cube : list (list (list Z))) p r dp dr :
  Forall (fun plane => Zlength plane = 41 /\
    Forall (fun row => Zlength row = 40) plane) cube ->
  0 <= p < Zlength cube -> 0 <= r < 41 ->
  sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cube)) =
  Znth r (Znth p cube dp) dr.
Proof.
  intros H. revert p.
  induction H as [|plane planes [Hlen Hrows] Hplanes IH]; intros p Hp Hr.
  - rewrite Zlength_nil in Hp; lia.
  - rewrite Zlength_cons in Hp.
    change (concat (concat (plane::planes))) with (concat (plane ++ concat planes)). rewrite concat_app.
    pose proof (concat_uniform_length__candidate plane 40 Hrows) as Hflat.
    destruct (Z.eq_dec p 0) as [->|Hnz].
    + rewrite Znth0_cons.
      change (sublist (r*40) (r*40+40)
        (concat plane ++ concat (concat planes)) = Znth r plane dr).
      rewrite sublist_split_app_l by lia.
      apply concat_uniform_block__candidate; try lia; assumption.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ (41*40) (concat plane) (concat (concat planes))) by lia.
      replace ((p*41+r)*40-41*40) with (((p-1)*41+r)*40) by ring.
      replace ((p*41+r)*40+40-41*40) with (((p-1)*41+r)*40+40) by ring.
      apply IH; lia.
Qed.
Lemma table_concat_length__table_exits {A : Type} (rows : list (list A)) width :
  Forall (fun row => Zlength row = width) rows ->
  Zlength (concat rows) = Zlength rows * width.
Proof.
  intros H; induction H as [|row rows Hr Hrs IH].
  - rewrite !Zlength_nil; lia.
  - simpl concat. rewrite Zlength_app, Zlength_cons, Hr, IH. lia.
Qed.
Lemma table_concat_row__table_exits {A : Type} (rows : list (list A)) width index default :
  0 <= width -> Forall (fun row => Zlength row = width) rows ->
  0 <= index < Zlength rows ->
  sublist (index*width) (index*width+width) (concat rows) = Znth index rows default.
Proof.
  intros Hw Hr. revert index.
  induction Hr as [|row rows Hrow Hrows IH]; intros index Hi.
  - rewrite Zlength_nil in Hi; lia.
  - rewrite Zlength_cons in Hi. simpl concat.
    destruct (Z.eq_dec index 0) as [->|Hneq].
    + rewrite Znth0_cons.
      replace (0*width+width) with (Zlength row) by lia.
      apply sublist_app_exact1.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ width row (concat rows)) by (try assumption; nia).
      replace (index*width-width) with ((index-1)*width) by ring.
      replace (index*width+width-width) with ((index-1)*width+width) by ring.
      apply IH. lia.
Qed.
Lemma p1018_progress_flat_block__table_exits (cube : list (list (list Z))) p r plane_default row_default :
  Forall (fun plane => Zlength plane = 41 /\
    Forall (fun row => Zlength row = 40) plane) cube ->
  0 <= p < Zlength cube -> 0 <= r < 41 ->
  sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cube)) =
  Znth r (Znth p cube plane_default) row_default.
Proof.
  intros H. revert p.
  induction H as [|plane tail [Hcount Hrows] Htail IH]; intros p Hp Hr.
  - rewrite Zlength_nil in Hp; lia.
  - rewrite Zlength_cons in Hp.
    change (concat (concat (plane::tail))) with (concat (plane ++ concat tail)).
    rewrite concat_app.
    pose proof (table_concat_length__table_exits plane 40 Hrows) as Hflat.
    destruct (Z.eq_dec p 0) as [->|Hnz].
    + rewrite Znth0_cons.
      change (sublist (r*40) (r*40+40) (concat plane ++ concat (concat tail)) = Znth r plane row_default).
      rewrite sublist_split_app_l by lia.
      apply table_concat_row__table_exits; try lia; assumption.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ (41*40) (concat plane) (concat (concat tail))) by lia.
      replace ((p*41+r)*40-41*40) with (((p-1)*41+r)*40) by ring.
      replace ((p*41+r)*40+40-41*40) with (((p-1)*41+r)*40+40) by ring.
      apply IH; lia.
Qed.
Lemma result_concat_length__final_result (rows : list (list Z)) :
  Forall (fun row => Zlength row = 40) rows ->
  Zlength (concat rows) = Zlength rows * 40.
Proof.
  intros H; induction H as [|row rows Hrow Hrows IH].
  - rewrite !Zlength_nil; lia.
  - simpl concat. rewrite Zlength_app, Zlength_cons, Hrow, IH. lia.
Qed.
Lemma result_plane_row__final_result (rows : list (list Z)) r d :
  Forall (fun row => Zlength row = 40) rows ->
  0 <= r < Zlength rows ->
  sublist (r*40) (r*40+40) (concat rows) = Znth r rows d.
Proof.
  intros H. revert r.
  induction H as [|row rows Hrow Hrows IH]; intros r Hr.
  - rewrite Zlength_nil in Hr; lia.
  - rewrite Zlength_cons in Hr. simpl concat.
    destruct (Z.eq_dec r 0) as [->|Hnz].
    + rewrite Znth0_cons.
      replace (0*40+40) with (Zlength row) by lia.
      apply sublist_app_exact1.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ 40 row (concat rows)) by lia.
      replace (r*40-40) with ((r-1)*40) by ring.
      replace (r*40+40-40) with ((r-1)*40+40) by ring.
      apply IH. lia.
Qed.
Lemma p1018_result_flat_block__final_result (cube : list (list (list Z))) p r dplane drow :
  Forall (fun plane => Zlength plane = 41 /\
    Forall (fun row => Zlength row = 40) plane) cube ->
  0 <= p < Zlength cube -> 0 <= r < 41 ->
  sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cube)) =
  Znth r (Znth p cube dplane) drow.
Proof.
  intros H. revert p.
  induction H as [|plane planes [Hn Hrows] Hplanes IH]; intros p Hp Hr.
  - rewrite Zlength_nil in Hp; lia.
  - rewrite Zlength_cons in Hp.
    change (concat (concat (plane::planes))) with (concat (plane ++ concat planes)).
    rewrite concat_app.
    pose proof (result_concat_length__final_result plane Hrows) as Hlen.
    destruct (Z.eq_dec p 0) as [->|Hnz].
    + rewrite Znth0_cons.
      change (sublist (r*40) (r*40+40) (concat plane ++ concat (concat planes)) = Znth r plane drow).
      rewrite sublist_split_app_l by lia.
      apply result_plane_row__final_result; try lia; assumption.
    + rewrite Znth_cons by lia.
      rewrite (sublist_split_app_r _ _ (41*40) (concat plane) (concat (concat planes))) by lia.
      replace ((p*41+r)*40-41*40) with (((p-1)*41+r)*40) by ring.
      replace ((p*41+r)*40+40-41*40) with (((p-1)*41+r)*40+40) by ring.
      apply IH; lia.
Qed.
Lemma result_digit_membership__final_result (P : Z -> Prop) cube p r dp dr :
  0 <= p < Zlength cube ->
  0 <= r < Zlength (Znth p cube dp) ->
  Forall P (concat (concat cube)) ->
  Forall P (Znth r (Znth p cube dp) dr).
Proof.
  intros Hp Hr Hall.
  apply Forall_forall; intros x Hx.
  apply (proj1 (Forall_forall _ _) Hall x).
  apply in_concat. exists (Znth r (Znth p cube dp) dr). split; [|exact Hx].
  apply in_concat. exists (Znth p cube dp).
  split; apply Znth_In_Zlength; assumption.
Qed.
