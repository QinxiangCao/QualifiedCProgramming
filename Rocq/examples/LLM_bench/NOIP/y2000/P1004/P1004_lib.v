From Stdlib Require Export ZArith List.
Require Export AUXLib.ListLib.
Require Export SimpleC.EE.LLM_bench.Codeforces.GraphInstances.
Require Export GraphLib.reachable.vpath.
Require Export MaxMinLib.MaxMin.
Require Export SumLib.Sum SumLib.ZRange.
Import ListNotations.
Local Open Scope Z_scope.

Definition GridGraph (n : Z) : ZGraph :=
  {| zv := fun v => 0 <= v < n*n;
     ze := fun u v => 0 <= u < n*n /\ 0 <= v < n*n /\
       (v = u+n \/ (v = u+1 /\ u/n = v/n)) |}.

Definition Collected (n : Z) (g p q : list Z) : Z :=
  Sum.sum (fun v : Z => 0 <= v < n*n)
    (fun v => if in_dec Z.eq_dec v (p ++ q) then Znth v g 0 else 0).

Definition TwoPathMaximum (n : Z) (g : list Z)
    (i j x y answer : Z) : Prop :=
  max_value_of_subset Z.le
    (fun pq : list Z * list Z =>
      valid_vpath (GridGraph n) 0 (fst pq) ((i-1)*n+j-1) /\
      valid_vpath (GridGraph n) 0 (snd pq) ((x-1)*n+y-1))
    (fun pq => Collected n g (fst pq) (snd pq)) answer.

Definition GridTableProgress (n : Z) (g values : list Z) (upto : Z) : Prop :=
  forall i j x y, 0 <= i <= n -> 0 <= j <= n ->
    0 <= x <= n -> 0 <= y <= n ->
    let slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y in
    ((i=0 \/ j=0 \/ x=0 \/ y=0 \/ i+j<>x+y \/ upto<=slot) ->
       Znth slot values 0 = 0) /\
    ((1<=i /\ 1<=j /\ 1<=x /\ 1<=y /\ i+j=x+y /\ slot<upto) ->
       TwoPathMaximum n g i j x y (Znth slot values 0)).

From Stdlib Require Import Lia.
From Stdlib Require Import Classical_Prop.
Lemma zero_prefix_write__initialization (l : list Z) t :
  0 <= t -> Forall (Z.eq 0) (sublist 0 t l) ->
  Forall (Z.eq 0) (sublist 0 (t+1) (replace_Znth t 0 l)).
Proof.
  intros Ht Hz.
  assert (Hnat : forall (m : nat) (xs : list Z),
    Forall (Z.eq 0) (firstn m xs) ->
    Forall (Z.eq 0) (firstn (S m) (replace_nth m xs 0))).
  { induction m as [|m IH]; intros [|a xs] H; simpl in *.
    - constructor.
    - constructor; [reflexivity|constructor].
    - constructor.
    - inversion H; subst. constructor; [assumption|apply IH; assumption]. }
  unfold sublist, replace_Znth in *; simpl in *.
  replace (Z.to_nat (t+1)) with (S (Z.to_nat t)) by lia.
  apply Hnat. exact Hz.
Qed.
Lemma grid_zero_start__initialization n g values :
  1 <= n ->
  Forall (Z.eq 0) values ->
  Zlength values = (n+1)*(n+1)*(n+1)*(n+1) ->
  GridTableProgress n g values ((((n+1)+1)*(n+1)+1)*(n+1)+1).
Proof.
  intros Hn Hz Hlen.
  unfold GridTableProgress.
  intros i j x y Hi Hj Hx Hy.
  cbn zeta.
  set (slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y).
  assert (Hslot : 0 <= slot < Zlength values).
  { unfold slot. rewrite Hlen. nia. }
  pose proof (Forall_Znth_Zlength (Z.eq 0) values 0 slot Hz Hslot) as Hzero.
  split; intros H.
  - symmetry. exact Hzero.
  - destruct H as (Hi1&Hj1&Hx1&Hy1&Hdiag&Hbefore).
    unfold slot in Hbefore. nia.
Qed.
Lemma slot_bounds__synchronized_transitions n i j x y :
  1 <= n <= 9 -> 0 <= i <= n -> 0 <= j <= n ->
  0 <= x <= n -> 0 <= y <= n ->
  0 <= ((i*(n+1)+j)*(n+1)+x)*(n+1)+y < (n+1)*(n+1)*(n+1)*(n+1).
Proof. intros; nia. Qed.
Lemma slot_injective__synchronized_transitions n i j x y a b c d :
  1 <= n <= 9 ->
  0 <= i <= n -> 0 <= j <= n -> 0 <= x <= n -> 0 <= y <= n ->
  0 <= a <= n -> 0 <= b <= n -> 0 <= c <= n -> 0 <= d <= n ->
  ((i*(n+1)+j)*(n+1)+x)*(n+1)+y =
  ((a*(n+1)+b)*(n+1)+c)*(n+1)+d ->
  i=a /\ j=b /\ x=c /\ y=d.
Proof.
  intros Hn Hi Hj Hx Hy Ha Hb Hc Hd Heq.
  assert (n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8 \/ n=9) by lia.
  repeat match goal with H : _ \/ _ |- _ => destruct H end; subst n; lia.
Qed.
Lemma forall_write__synchronized_transitions (P : Z -> Prop) xs k v :
  Forall P xs -> P v -> Forall P (replace_Znth k v xs).
Proof.
  intros Hxs Hv. unfold replace_Znth.
  generalize (Z.to_nat k). induction Hxs; intros m; simpl; [constructor|].
  destruct m; simpl; constructor; auto.
Qed.
Lemma replace_current_progress__synchronized_transitions n g values i j x y v :
  1 <= n <= 9 -> 1 <= i <= n -> 1 <= j <= n ->
  1 <= x <= n -> 1 <= y <= n -> i+j=x+y ->
  Zlength values=(n+1)*(n+1)*(n+1)*(n+1) ->
  let slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y in
  GridTableProgress n g values slot ->
  TwoPathMaximum n g i j x y v ->
  GridTableProgress n g (replace_Znth slot v values) (slot+1).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag Hlen.
  cbn zeta.
  set (slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y).
  intros Hprogress Hnew.
  assert (Hslot : 0 <= slot < Zlength values).
  { unfold slot. rewrite Hlen. apply slot_bounds__synchronized_transitions; lia. }
  unfold GridTableProgress.
  intros a b c d Ha Hb Hc Hd. cbn zeta.
  set (other := ((a*(n+1)+b)*(n+1)+c)*(n+1)+d).
  assert (Hother : 0 <= other < Zlength values).
  { unfold other. rewrite Hlen. apply slot_bounds__synchronized_transitions; lia. }
  specialize (Hprogress a b c d Ha Hb Hc Hd).
  cbn zeta in Hprogress. change
    ((a=0 \/ b=0 \/ c=0 \/ d=0 \/ a+b<>c+d \/ slot<=other ->
      Znth other values 0=0) /\
    (1<=a /\ 1<=b /\ 1<=c /\ 1<=d /\ a+b=c+d /\ other<slot ->
      TwoPathMaximum n g a b c d (Znth other values 0))) in Hprogress.
  destruct (Z.eq_dec slot other) as [Heq|Hneq].
  - assert (Hcoords : i=a /\ j=b /\ x=c /\ y=d).
    { apply (slot_injective__synchronized_transitions n i j x y a b c d); try lia. }
    destruct Hcoords as (->&->&->&->).
    rewrite <- Heq.
    rewrite Znth_replace_Znth_Same by exact Hslot.
    split.
    + intros Hbad. destruct Hbad as [Hbad|[Hbad|[Hbad|[Hbad|[Hbad|Hbad]]]]]; lia.
    + intros _. exact Hnew.
  - rewrite Znth_replace_Znth_Diff by assumption.
    destruct Hprogress as [Hz Hopt].
    split.
    + intros Hbad. apply Hz.
      destruct Hbad as [Hbad|[Hbad|[Hbad|[Hbad|[Hbad|Hbad]]]]]; tauto || (right;right;right;right;right;lia).
    + intros (Ha1&Hb1&Hc1&Hd1&Hdiag2&Hbefore).
      apply Hopt. repeat split; try assumption; lia.
Qed.
Lemma grid_step_rank__synchronized_transitions n u v :
  0 < n -> reachable_basic.step (GridGraph n) u v ->
  v/n + v mod n = u/n + u mod n + 1.
Proof.
  intros Hn [edge Hstep].
  change (u = fst edge /\ v = snd edge /\
    (0 <= u < n*n /\ 0 <= v < n*n /\
      (v=u+n \/ (v=u+1 /\ u/n=v/n))) /\
    0 <= u < n*n /\ 0 <= v < n*n) in Hstep.
  destruct Hstep as (_&_&(Hu&Hv&[Heq|[Heq Hdiv]])&_).
  - subst v.
    replace (u+n) with (u+1*n) by ring.
    rewrite Z.div_add, Z.mod_add by lia. lia.
  - pose proof (Z.div_mod u n ltac:(lia)) as Eu.
    pose proof (Z.div_mod v n ltac:(lia)) as Ev.
    rewrite <- Hdiv in Ev. nia.
Qed.
Lemma path_rank_and_length__synchronized_transitions n u p v :
  0 < n -> valid_vpath (GridGraph n) u p v ->
  Zlength p = (v/n+v mod n)-(u/n+u mod n)+1 /\
  Forall (fun z => u/n+u mod n <= z/n+z mod n <= v/n+v mod n) p.
Proof.
  intros Hn Hp.
  revert u p v Hp.
  eapply (valid_vpath_ind_n1 (GridGraph n)
    (fun u p v =>
      Zlength p = (v/n+v mod n)-(u/n+u mod n)+1 /\
      Forall (fun z => u/n+u mod n <= z/n+z mod n <= v/n+v mod n) p)).
  - intros u. rewrite Zlength_cons, Zlength_nil.
    split; [lia|constructor; [lia|constructor]].
  - intros u p v w Hp [Hlen Hbounds] Hstep.
    pose proof (grid_step_rank__synchronized_transitions n v w Hn Hstep) as Hr.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    split; [lia|].
    apply Forall_app. split.
    + apply Forall_forall. intros z Hz.
      pose proof (proj1 (Forall_forall _ _) Hbounds z Hz) as Hzbounds.
      destruct Hzbounds as [Hlo Hhi]. lia.
    + constructor; [|constructor].
      pose proof (valid_vpath_not_nil _ _ _ _ Hp) as Hnonempty.
      assert (Hlength : 0 < Zlength p).
      { rewrite Zlength_correct. destruct p; [contradiction|simpl;lia]. }
      lia.
Qed.
Lemma endpoint_rank__synchronized_transitions n i j :
  0 < n -> 1<=i -> 1<=j<=n ->
  ((i-1)*n+j-1)/n + ((i-1)*n+j-1) mod n = i+j-2.
Proof.
  intros Hn Hi Hj.
  replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
  rewrite Z.div_add, Z.mod_add by lia.
  rewrite Z.div_small, Z.mod_small by lia. lia.
Qed.
Lemma delta_sum__synchronized_transitions N t (g : list Z) :
  0 <= t < N ->
  Sum.sum (fun z : Z => 0 <= z < N)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0) = Znth t g 0.
Proof.
  intros Ht.
  rewrite (sum_Z_range_split 0 t N) by lia.
  rewrite (sum_Z_range_split t (t+1) N) by lia.
  assert (Hz1 : Sum.sum (fun z : Z => 0 <= z < t)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0)=0).
  { apply sum_Z_range_eq_zero. intros z Hz.
    destruct (Z.eq_dec z t); [lia|reflexivity]. }
  assert (Hz2 : Sum.sum (fun z : Z => t+1 <= z < N)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0)=0).
  { apply sum_Z_range_eq_zero. intros z Hz.
    destruct (Z.eq_dec z t); [lia|reflexivity]. }
  rewrite Hz1, Hz2, sum_Z_range_single.
  destruct (Z.eq_dec t t); [lia|contradiction].
Qed.
Lemma union_endpoint_extension__synchronized_transitions n g p q u v :
  0 <= u < n*n -> 0 <= v < n*n ->
  ~ In u (p++q) -> ~ In v (p++q) ->
  Collected n g (p++[u]) (q++[v]) =
  Collected n g p q + Znth u g 0 +
    (if Z.eq_dec u v then 0 else Znth v g 0).
Proof.
  intros Hu Hv Hnotu Hnotv.
  unfold Collected.
  transitivity (Sum.sum (fun z : Z => 0 <= z < n*n)
    (fun z => (if in_dec Z.eq_dec z (p++q) then Znth z g 0 else 0) +
      (if Z.eq_dec z u then Znth z g 0 else 0) +
      (if Z.eq_dec u v then 0 else
        if Z.eq_dec z v then Znth z g 0 else 0))).
  - apply Sum.sum_ext. intros z Hz.
    assert (Hm : In z ((p++[u])++(q++[v])) <->
      In z (p++q) \/ z=u \/ z=v).
    { repeat rewrite in_app_iff. simpl. intuition congruence. }
    repeat match goal with
    | |- context[if ?decision then _ else _] => destruct decision
    end; subst; try ring; exfalso; intuition congruence.
  - rewrite !Sum.sum_add.
    rewrite delta_sum__synchronized_transitions by exact Hu.
    destruct (Z.eq_dec u v).
    + rewrite sum_Z_range_zero. lia.
    + rewrite delta_sum__synchronized_transitions by exact Hv. reflexivity.
Qed.
Lemma step_predecessor__synchronized_transitions n i j u :
  0<n -> 1<=i<=n -> 1<=j<=n ->
  reachable_basic.step (GridGraph n) u ((i-1)*n+j-1) ->
  (1<i /\ u=(i-2)*n+j-1) \/
  (1<j /\ u=(i-1)*n+j-2).
Proof.
  intros Hn Hi Hj [edge Hstep].
  change (u=fst edge /\ ((i-1)*n+j-1)=snd edge /\
    (0<=u<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=u+n \/
       (((i-1)*n+j-1)=u+1 /\ u/n=((i-1)*n+j-1)/n))) /\
     0<=u<n*n /\ 0<=(i-1)*n+j-1<n*n) in Hstep.
  destruct Hstep as (_&_&(Hu&Hv&[Hdown|[Hright Hrow]])&_).
  - left. split; nia.
  - right.
    assert (Hmod : ((i-1)*n+j-1) mod n=j-1).
    { replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small; lia. }
    pose proof (Z.div_mod u n ltac:(lia)) as Eu.
    pose proof (Z.div_mod ((i-1)*n+j-1) n ltac:(lia)) as Ev.
    pose proof (Z.mod_pos_bound u n Hn) as Hmu.
    rewrite <- Hrow, Hmod in Ev.
    split; nia.
Qed.
Lemma path_last_decomposition__synchronized_transitions n i j p :
  0<n -> 1<=i<=n -> 1<=j<=n ->
  valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) ->
  (i=1 /\ j=1 /\ p=[0]) \/
  (exists prev, p=prev++[(i-1)*n+j-1] /\
    ((1<i /\ valid_vpath (GridGraph n) 0 prev ((i-2)*n+j-1)) \/
     (1<j /\ valid_vpath (GridGraph n) 0 prev ((i-1)*n+j-2)))).
Proof.
  intros Hn Hi Hj Hp.
  destruct (valid_vpath_inv_n1 _ _ _ _ Hp) as [[Heq Hsingle]|[prev [u [Heq [Hprev Hstep]]]]].
  - left. repeat split; try assumption; nia.
  - right. exists prev. split; [exact Heq|].
    destruct (step_predecessor__synchronized_transitions n i j u Hn Hi Hj Hstep)
      as [[Hi2 Hu]|[Hj2 Hu]]; subst u; auto.
Qed.
Lemma collected_bound__synchronized_transitions n g p q :
  0<=n -> Zlength g=n*n ->
  Forall (Z.le 0) g -> Forall (Z.ge 30) g ->
  0 <= Collected n g p q <= 30*(Zlength p+Zlength q).
Proof.
  intros Hn Hlen Hlo Hhi.
  unfold Collected. rewrite sum_range_unfold.
  set (xs := p++q).
  set (selected := filter (fun z => if in_dec Z.eq_dec z xs then true else false)
    (Zrange 0 (n*n))).
  assert (Hfilter : forall vs,
    fold_right (fun z acc => (if in_dec Z.eq_dec z xs then Znth z g 0 else 0)+acc) 0 vs =
    fold_right (fun z acc => Znth z g 0+acc) 0
      (filter (fun z => if in_dec Z.eq_dec z xs then true else false) vs)).
  { induction vs as [|z vs IH]; simpl; auto.
    destruct (in_dec Z.eq_dec z xs); simpl; rewrite IH; lia. }
  rewrite Hfilter.
  change (0<=fold_right (fun z acc => Znth z g 0+acc) 0 selected <=
    30*(Zlength p+Zlength q)).
  assert (Hinc : incl selected xs).
  { intros z Hz. unfold selected in Hz. apply filter_In in Hz.
    destruct Hz as [_ Hz]. destruct (in_dec Z.eq_dec z xs); [assumption|discriminate]. }
  assert (Hnd : NoDup selected).
  { unfold selected. apply NoDup_filter_bool, NoDup_Zrange. }
  pose proof (NoDup_incl_length Hnd Hinc) as Hcount.
  assert (Hweights : forall z, In z selected -> 0<=Znth z g 0<=30).
  { intros z Hz. unfold selected in Hz. apply filter_In in Hz.
    destruct Hz as [Hz _]. apply In_Zrange in Hz.
    split.
    - apply (Forall_Znth_Zlength _ _ 0 z Hlo). lia.
    - apply Z.ge_le. apply (Forall_Znth_Zlength _ _ 0 z Hhi). lia. }
  assert (Hfold : forall vs, (forall z, In z vs -> 0<=Znth z g 0<=30) ->
    0<=fold_right (fun z acc => Znth z g 0+acc) 0 vs<=30*Zlength vs).
  { induction vs as [|z vs IH]; intros Hw; cbn [fold_right].
    - rewrite Zlength_nil. lia.
    - rewrite Zlength_cons. specialize (IH ltac:(intros z' Hz';apply Hw;right;assumption)).
      specialize (Hw z (or_introl eq_refl)). lia. }
  specialize (Hfold selected Hweights).
  rewrite <- Zlength_app.
  fold xs. rewrite !Zlength_correct in *. lia.
Qed.
Lemma two_path_bound__synchronized_transitions n g i j x y answer :
  1<=n<=9 -> 1<=i<=n -> 1<=j<=n ->
  1<=x<=n -> 1<=y<=n -> Zlength g=n*n ->
  Forall (Z.le 0) g -> Forall (Z.ge 30) g ->
  TwoPathMaximum n g i j x y answer ->
  0<=answer<=1020.
Proof.
  intros Hn Hi Hj Hx Hy Hlen Hlo Hhi Hopt.
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [[p q] [[[Hp Hq] Hbest] Hanswer]].
  cbn [fst snd] in *.
  pose proof (path_rank_and_length__synchronized_transitions n 0 p
    ((i-1)*n+j-1) ltac:(lia) Hp) as [Hlp _].
  pose proof (path_rank_and_length__synchronized_transitions n 0 q
    ((x-1)*n+y-1) ltac:(lia) Hq) as [Hlq _].
  rewrite (endpoint_rank__synchronized_transitions n i j ltac:(lia) ltac:(lia) Hj) in Hlp.
  rewrite (endpoint_rank__synchronized_transitions n x y ltac:(lia) ltac:(lia) Hy) in Hlq.
  rewrite Z.div_0_l, Z.mod_0_l in Hlp, Hlq by lia.
  pose proof (collected_bound__synchronized_transitions n g p q ltac:(lia)
    Hlen Hlo Hhi) as Hweight.
  lia.
Qed.
Lemma grid_step_down__synchronized_transitions n i j :
  0<n -> 1<i<=n -> 1<=j<=n ->
  reachable_basic.step (GridGraph n) ((i-2)*n+j-1) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj.
  exists (((i-2)*n+j-1),((i-1)*n+j-1)).
  change (((i-2)*n+j-1)=((i-2)*n+j-1) /\
    ((i-1)*n+j-1)=((i-1)*n+j-1) /\
    (0<=(i-2)*n+j-1<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=((i-2)*n+j-1)+n \/
       (((i-1)*n+j-1)=((i-2)*n+j-1)+1 /\
        ((i-2)*n+j-1)/n=((i-1)*n+j-1)/n))) /\
    0<=(i-2)*n+j-1<n*n /\ 0<=(i-1)*n+j-1<n*n).
  repeat split; try nia.
Qed.
Lemma grid_step_right__synchronized_transitions n i j :
  0<n -> 1<=i<=n -> 1<j<=n ->
  reachable_basic.step (GridGraph n) ((i-1)*n+j-2) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj.
  exists (((i-1)*n+j-2),((i-1)*n+j-1)).
  change (((i-1)*n+j-2)=((i-1)*n+j-2) /\
    ((i-1)*n+j-1)=((i-1)*n+j-1) /\
    (0<=(i-1)*n+j-2<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=((i-1)*n+j-2)+n \/
       (((i-1)*n+j-1)=((i-1)*n+j-2)+1 /\
        ((i-1)*n+j-2)/n=((i-1)*n+j-1)/n))) /\
    0<=(i-1)*n+j-2<n*n /\ 0<=(i-1)*n+j-1<n*n).
  repeat split; try nia.
  right. split; [ring|].
  replace ((i-1)*n+j-2) with ((j-2)+(i-1)*n) by ring.
  replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
  rewrite !Z.div_add by lia. rewrite !Z.div_small by lia. reflexivity.
Qed.
Lemma new_endpoint_absent__synchronized_transitions n a b p i j :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=i<=n -> 1<=j<=n ->
  a+b<i+j ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  ~ In ((i-1)*n+j-1) p.
Proof.
  intros Hn Ha Hb Hi Hj Hrank Hp Hin.
  pose proof (path_rank_and_length__synchronized_transitions n 0 p
    ((a-1)*n+b-1) Hn Hp) as [_ Hbounds].
  pose proof (proj1 (Forall_forall _ _) Hbounds _ Hin) as Hpoint.
  rewrite (endpoint_rank__synchronized_transitions n a b Hn ltac:(lia) Hb),
    (endpoint_rank__synchronized_transitions n i j Hn ltac:(lia) Hj) in Hpoint.
  lia.
Qed.
Lemma extend_pair_attainment__synchronized_transitions n g a b c d i j x y best :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=c<=n -> 1<=d<=n ->
  1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  a+b<i+j -> c+d<x+y -> i+j=x+y ->
  reachable_basic.step (GridGraph n) ((a-1)*n+b-1) ((i-1)*n+j-1) ->
  reachable_basic.step (GridGraph n) ((c-1)*n+d-1) ((x-1)*n+y-1) ->
  TwoPathMaximum n g a b c d best ->
  exists p q,
    valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) /\
    valid_vpath (GridGraph n) 0 q ((x-1)*n+y-1) /\
    Collected n g p q =
      best + Znth ((i-1)*n+j-1) g 0 +
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0).
Proof.
  intros Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hstep1 Hstep2 Hopt.
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [[p q] [[[Hp Hq] Hbest] Hvalue]].
  cbn [fst snd] in *.
  exists (p++[(i-1)*n+j-1]), (q++[(x-1)*n+y-1]).
  split; [eapply valid_vpath_snoc; eauto|].
  split; [eapply valid_vpath_snoc; eauto|].
  rewrite union_endpoint_extension__synchronized_transitions.
  - rewrite Hvalue.
    destruct (Z.eq_dec ((i-1)*n+j-1) ((x-1)*n+y-1));
    destruct (Z.eq_dec i x); try reflexivity; exfalso; nia.
  - nia.
  - nia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__synchronized_transitions n a b p i j); eauto.
    + eapply (new_endpoint_absent__synchronized_transitions n c d q i j); eauto; lia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__synchronized_transitions n a b p x y); eauto; lia.
    + eapply (new_endpoint_absent__synchronized_transitions n c d q x y); eauto.
Qed.
Lemma pair_extension_value__synchronized_transitions n g a b c d i j x y p q :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=c<=n -> 1<=d<=n ->
  1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  a+b<i+j -> c+d<x+y -> i+j=x+y ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  valid_vpath (GridGraph n) 0 q ((c-1)*n+d-1) ->
  Collected n g (p++[(i-1)*n+j-1]) (q++[(x-1)*n+y-1]) =
    Collected n g p q + Znth ((i-1)*n+j-1) g 0 +
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0).
Proof.
  intros Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hp Hq.
  rewrite union_endpoint_extension__synchronized_transitions.
  - destruct (Z.eq_dec ((i-1)*n+j-1) ((x-1)*n+y-1));
    destruct (Z.eq_dec i x); try reflexivity; exfalso; nia.
  - nia.
  - nia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__synchronized_transitions n a b p i j); eauto.
    + eapply (new_endpoint_absent__synchronized_transitions n c d q i j); eauto; lia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__synchronized_transitions n a b p x y); eauto; lia.
    + eapply (new_endpoint_absent__synchronized_transitions n c d q x y); eauto.
Qed.
Lemma previous_pair__synchronized_transitions n i j x y p q :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j=x+y -> 2<i+j ->
  valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) ->
  valid_vpath (GridGraph n) 0 q ((x-1)*n+y-1) ->
  exists a b c d pp qq,
    ((a=i-1 /\ b=j /\ 1<i) \/ (a=i /\ b=j-1 /\ 1<j)) /\
    ((c=x-1 /\ d=y /\ 1<x) \/ (c=x /\ d=y-1 /\ 1<y)) /\
    p=pp++[(i-1)*n+j-1] /\ q=qq++[(x-1)*n+y-1] /\
    valid_vpath (GridGraph n) 0 pp ((a-1)*n+b-1) /\
    valid_vpath (GridGraph n) 0 qq ((c-1)*n+d-1).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag Hrank Hp Hq.
  destruct (path_last_decomposition__synchronized_transitions n i j p Hn Hi Hj Hp)
    as [(Hi0&Hj0&Hp0)|[pp [Hp0 Hpredp]]]; [lia|].
  destruct (path_last_decomposition__synchronized_transitions n x y q Hn Hx Hy Hq)
    as [(Hx0&Hy0&Hq0)|[qq [Hq0 Hpredq]]]; [lia|].
  destruct Hpredp as [[Hip Hpp]|[Hjp Hpp]];
    destruct Hpredq as [[Hxq Hqq]|[Hyq Hqq]].
  - exists (i-1),j,(x-1),y,pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [left|left]; repeat split; lia.
  - exists (i-1),j,x,(y-1),pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [left|right]; repeat split; lia.
  - exists i,(j-1),(x-1),y,pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [right|left]; repeat split; lia.
  - exists i,(j-1),x,(y-1),pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [right|right]; repeat split; lia.
Qed.
Lemma origin_collected__synchronized_transitions n g :
  0<n -> Collected n g [0] [0] = Znth 0 g 0.
Proof.
  intros Hn. unfold Collected.
  transitivity (Sum.sum (fun z:Z => 0<=z<n*n)
    (fun z => if Z.eq_dec z 0 then Znth z g 0 else 0)).
  - apply Sum.sum_ext. intros z Hz. simpl.
    destruct (Z.eq_dec z 0); subst;
      repeat match goal with |- context[if ?decision then _ else _] => destruct decision end;
      try reflexivity; exfalso; simpl in *; intuition congruence.
  - apply delta_sum__synchronized_transitions. nia.
Qed.
Lemma origin_maximum__synchronized_transitions n g :
  0<n -> TwoPathMaximum n g 1 1 1 1 (Znth 0 g 0).
Proof.
  intros Hn.
  assert (Hpath : forall p, valid_vpath (GridGraph n) 0 p 0 -> p=[0]).
  { intros p Hp.
    pose proof (path_last_decomposition__synchronized_transitions n 1 1 p Hn
      ltac:(lia) ltac:(lia) Hp) as [(Hi&Hj&Heq)|[pp [Heq [[Hbad Hpp]|[Hbad Hpp]]]]];
      try lia; assumption. }
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
  exists ([0],[0]). cbn [fst snd].
  replace ((1-1)*n+1-1) with 0 by ring.
  split.
  - split.
    + split; apply valid_vpath_empty.
    + intros [p q] [Hp Hq]. cbn [fst snd] in *.
      rewrite (Hpath p Hp), (Hpath q Hq). lia.
  - apply origin_collected__synchronized_transitions. assumption.
Qed.
Lemma predecessor_choice_step__synchronized_transitions n i j a b :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=a<=n -> 1<=b<=n ->
  ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) ->
  reachable_basic.step (GridGraph n) ((a-1)*n+b-1) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj Ha Hb [[-> ->]|[-> ->]].
  - replace (i-1-1) with (i-2) by lia.
    apply grid_step_down__synchronized_transitions; lia.
  - replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring.
    apply grid_step_right__synchronized_transitions; lia.
Qed.
Lemma two_path_upper__synchronized_transitions n g a b c d value p q :
  TwoPathMaximum n g a b c d value ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  valid_vpath (GridGraph n) 0 q ((c-1)*n+d-1) ->
  Collected n g p q <= value.
Proof.
  intros Hopt Hp Hq.
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [pq [[Hlegal Hbound] Hvalue]].
  specialize (Hbound (p,q) (conj Hp Hq)).
  cbn [fst snd] in Hbound. rewrite Hvalue in Hbound. exact Hbound.
Qed.
Lemma four_predecessor_recurrence__synchronized_transitions
    n g i j x y (f : Z -> Z -> Z -> Z -> Z) best :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j=x+y ->
  let C := fun a b c d =>
    ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) /\
    ((c=x-1 /\ d=y) \/ (c=x /\ d=y-1)) in
  (forall a b c d, C a b c d -> 0<=f a b c d) ->
  (forall a b c d, C a b c d -> f a b c d<=best) ->
  (exists a b c d, C a b c d /\ f a b c d=best) ->
  (forall a b c d, C a b c d ->
    (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) ->
    TwoPathMaximum n g a b c d (f a b c d)) ->
  (forall a b c d, C a b c d ->
    ~ (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) -> f a b c d=0) ->
  TwoPathMaximum n g i j x y
    (best+Znth ((i-1)*n+j-1) g 0+
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0)).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag.
  cbn zeta.
  set (C := fun a b c d : Z =>
    ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) /\
    ((c=x-1 /\ d=y) \/ (c=x /\ d=y-1))).
  intros Hnonneg Hbound Hattains Hsem Hzero.
  destruct (Z.eq_dec (i+j) 2) as [Hstart|Hnotstart].
  - assert (i=1 /\ j=1 /\ x=1 /\ y=1) as (->&->&->&->) by lia.
    destruct Hattains as (a&b&c&d&HC&Hbest).
    assert (Hbad : ~(1<=a /\ 1<=b /\ 1<=c /\ 1<=d)).
    { unfold C in HC. intuition lia. }
    pose proof (Hzero a b c d HC Hbad) as Hz.
    assert (Hbestzero : best=0) by lia. rewrite Hbestzero.
    replace ((1-1)*n+1-1) with 0 by ring.
    destruct (Z.eq_dec 1 1); [|contradiction].
    replace (0+Znth 0 g 0+0) with (Znth 0 g 0) by ring.
    apply origin_maximum__synchronized_transitions. assumption.
  - assert (Hrank : 2<i+j) by lia.
    assert (Hfallback : exists a b c d, C a b c d /\
      (1<=a /\ 1<=b /\ 1<=c /\ 1<=d)).
    { destruct (Z_le_gt_dec i 1); destruct (Z_le_gt_dec x 1).
      - exists i,(j-1),x,(y-1). unfold C. repeat split; auto; lia.
      - exists i,(j-1),(x-1),y. unfold C. repeat split; auto; lia.
      - exists (i-1),j,x,(y-1). unfold C. repeat split; auto; lia.
      - exists (i-1),j,(x-1),y. unfold C. repeat split; auto; lia. }
    assert (Hgood : exists a b c d, C a b c d /\
      (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) /\ f a b c d=best).
    { destruct Hattains as (a&b&c&d&HC&Hbest).
      destruct (classic (1<=a /\ 1<=b /\ 1<=c /\ 1<=d)) as [Hpos|Hbad].
      - exists a,b,c,d. auto.
      - pose proof (Hzero a b c d HC Hbad) as Hz.
        destruct Hfallback as (a'&b'&c'&d'&HC'&Hpos').
        pose proof (Hnonneg a' b' c' d' HC') as Hlow.
        pose proof (Hbound a' b' c' d' HC') as Hhigh.
        exists a',b',c',d'. split; [exact HC'|]. split; [exact Hpos'|lia]. }
    destruct Hgood as (a&b&c&d&HC&Hpos&Hbest).
    assert (Ha : 1<=a<=n) by (unfold C in HC; intuition lia).
    assert (Hb : 1<=b<=n) by (unfold C in HC; intuition lia).
    assert (Hc : 1<=c<=n) by (unfold C in HC; intuition lia).
    assert (Hd : 1<=d<=n) by (unfold C in HC; intuition lia).
    assert (Hab : a+b<i+j) by (unfold C in HC; intuition lia).
    assert (Hcd : c+d<x+y) by (unfold C in HC; intuition lia).
    pose proof (Hsem a b c d HC Hpos) as Hopt.
    rewrite Hbest in Hopt.
    pose proof (predecessor_choice_step__synchronized_transitions n i j a b
      Hn Hi Hj Ha Hb (proj1 HC)) as Hstep1.
    pose proof (predecessor_choice_step__synchronized_transitions n x y c d
      Hn Hx Hy Hc Hd (proj2 HC)) as Hstep2.
    destruct (extend_pair_attainment__synchronized_transitions n g a b c d i j x y best
      Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hstep1 Hstep2 Hopt)
      as (p&q&Hp&Hq&Hvalue).
    unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
    exists (p,q). cbn [fst snd].
    split; [split; [exact (conj Hp Hq)|]|exact Hvalue].
    intros [r s] [Hr Hs]. cbn [fst snd] in *.
    destruct (previous_pair__synchronized_transitions n i j x y r s
      Hn Hi Hj Hx Hy Hdiag Hrank Hr Hs)
      as (aa&bb&cc&dd&rr&ss&Hchoice1&Hchoice2&Hre&Hse&Hrr&Hss).
    assert (HCprev : C aa bb cc dd) by (unfold C; intuition).
    assert (Hppos : 1<=aa /\ 1<=bb /\ 1<=cc /\ 1<=dd) by (intuition lia).
    pose proof (Hsem aa bb cc dd HCprev Hppos) as Hprevopt.
    pose proof (two_path_upper__synchronized_transitions n g aa bb cc dd
      (f aa bb cc dd) rr ss Hprevopt Hrr Hss) as Hweightprev.
    pose proof (Hbound aa bb cc dd HCprev) as Hboundprev.
    subst r s.
    rewrite (pair_extension_value__synchronized_transitions n g aa bb cc dd
      i j x y rr ss Hn ltac:(intuition lia) ltac:(intuition lia)
      ltac:(intuition lia) ltac:(intuition lia) Hi Hj Hx Hy
      ltac:(intuition lia) ltac:(intuition lia) Hdiag Hrr Hss).
    rewrite Hvalue. lia.
Qed.
Lemma table_transition_write__synchronized_transitions n g values i j x y best :
  1<=n<=9 -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j=x+y ->
  Zlength g=n*n -> Zlength values=(n+1)*(n+1)*(n+1)*(n+1) ->
  Forall (Z.le 0) g -> Forall (Z.ge 30) g ->
  Forall (Z.le 0) values -> Forall (Z.ge 1020) values ->
  let slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y in
  let f := fun a b c d => Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) values 0 in
  GridTableProgress n g values slot ->
  f (i-1) j (x-1) y<=best -> f (i-1) j x (y-1)<=best ->
  f i (j-1) (x-1) y<=best -> f i (j-1) x (y-1)<=best ->
  (best=f (i-1) j (x-1) y \/ best=f (i-1) j x (y-1) \/
   best=f i (j-1) (x-1) y \/ best=f i (j-1) x (y-1)) ->
  let value := best+Znth ((i-1)*n+j-1) g 0+
    (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0) in
  GridTableProgress n g (replace_Znth slot value values) (slot+1) /\
  Forall (Z.le 0) (replace_Znth slot value values) /\
  Forall (Z.ge 1020) (replace_Znth slot value values).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag Hglen Hvlen Hglo Hghi Hvlo Hvhi.
  cbn zeta.
  set (slot := ((i*(n+1)+j)*(n+1)+x)*(n+1)+y).
  set (f := fun a b c d => Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) values 0).
  intros Hprogress Hb1 Hb2 Hb3 Hb4 Hattains.
  set (value := best+Znth ((i-1)*n+j-1) g 0+
    (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0)).
  assert (Hopt : TwoPathMaximum n g i j x y value).
  { unfold value.
    apply (four_predecessor_recurrence__synchronized_transitions n g i j x y f best);
      try lia.
    - intros a b c d HC.
      assert (Ha:0<=a<=n) by (intuition lia).
      assert (Hb:0<=b<=n) by (intuition lia).
      assert (Hc:0<=c<=n) by (intuition lia).
      assert (Hd:0<=d<=n) by (intuition lia).
      unfold f.
      apply (Forall_Znth_Zlength _ _ 0 _ Hvlo).
      rewrite Hvlen. apply slot_bounds__synchronized_transitions; assumption.
    - intros a b c d [[(->&->)|(->&->)] [(->&->)|(->&->)]]; assumption.
    - destruct Hattains as [Hb|[Hb|[Hb|Hb]]].
      + exists (i-1),j,(x-1),y. split; [auto|symmetry;assumption].
      + exists (i-1),j,x,(y-1). split; [auto|symmetry;assumption].
      + exists i,(j-1),(x-1),y. split; [auto|symmetry;assumption].
      + exists i,(j-1),x,(y-1). split; [auto|symmetry;assumption].
    - intros a b c d HC Hpositive.
      assert (Ha:0<=a<=n) by (intuition lia).
      assert (Hb:0<=b<=n) by (intuition lia).
      assert (Hc:0<=c<=n) by (intuition lia).
      assert (Hd:0<=d<=n) by (intuition lia).
      specialize (Hprogress a b c d Ha Hb Hc Hd).
      apply (proj2 Hprogress).
      destruct Hpositive as (Hapos&Hbpos&Hcpos&Hdpos).
      assert (Hdiagonal : a+b=c+d) by (destruct HC as [HC1 HC2]; intuition lia).
      assert (Hbefore : ((a*(n+1)+b)*(n+1)+c)*(n+1)+d<slot).
      { destruct HC as [[(->&->)|(->&->)] [(->&->)|(->&->)]];
          unfold slot; nia. }
      repeat split; assumption.
    - intros a b c d HC Hnotpositive.
      assert (Ha:0<=a<=n) by (intuition lia).
      assert (Hb:0<=b<=n) by (intuition lia).
      assert (Hc:0<=c<=n) by (intuition lia).
      assert (Hd:0<=d<=n) by (intuition lia).
      specialize (Hprogress a b c d Ha Hb Hc Hd).
      apply (proj1 Hprogress). intuition lia. }
  pose proof (two_path_bound__synchronized_transitions n g i j x y value
    Hn Hi Hj Hx Hy Hglen Hglo Hghi Hopt) as Hvaluebounds.
  split.
  - apply (replace_current_progress__synchronized_transitions n g values i j x y value);
      assumption.
  - split; apply forall_write__synchronized_transitions; try assumption.
    + lia.
    + apply Z.le_ge. lia.
Qed.
Lemma collected_swap__impossible_shared_branches n g p q :
 Collected n g p q = Collected n g q p.
Proof.
 unfold Collected. apply Sum.sum_ext. intros v Hv.
 destruct (in_dec Z.eq_dec v (p++q)) as [H|H];
 destruct (in_dec Z.eq_dec v (q++p)) as [K|K]; try reflexivity;
 exfalso; apply in_app_iff in H || apply in_app_iff in K;
 apply H || apply K; apply in_app_iff; tauto.
Qed.
Lemma max_swap__impossible_shared_branches n g i j x y a b :
 TwoPathMaximum n g i j x y a ->
 TwoPathMaximum n g x y i j b -> a=b.
Proof.
 unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
 intros [[p q] [[Hpq Ha] Hea]] [[r s] [[Hrs Hb] Heb]].
 cbv beta iota zeta delta [fst snd] in *. subst a b. destruct Hpq as [Hp Hq]. destruct Hrs as [Hr Hs].
 specialize (Ha (s,r) ltac:(cbv beta iota zeta delta [fst snd]; split; assumption)).
 specialize (Hb (q,p) ltac:(cbv beta iota zeta delta [fst snd]; split; assumption)).
 cbv beta iota zeta delta [fst snd] in *. rewrite collected_swap__impossible_shared_branches in Hb.
 rewrite (collected_swap__impossible_shared_branches n g s r) in Ha.
 lia.
Qed.
Lemma cross_equal__impossible_shared_branches n g values i j :
 1<=n -> 1<=i<=n -> 1<=j<=n ->
 GridTableProgress n g values (((i*(n+1)+j)*(n+1)+i)*(n+1)+j) ->
 Znth ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) values 0 =
 Znth (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) values 0.
Proof.
 intros Hn Hi Hj HG.
 pose proof (HG (i-1) j i (j-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [HB0 HB].
 pose proof (HG i (j-1) (i-1) j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [HC0 HC].
 cbn zeta in *.
 destruct (Z.eq_dec i 1) as [->|Hii].
 - rewrite HB0 by tauto. rewrite HC0 by tauto. reflexivity.
 - destruct (Z.eq_dec j 1) as [->|Hjj].
   + rewrite HB0 by tauto. rewrite HC0 by tauto. reflexivity.
   + apply (max_swap__impossible_shared_branches n g (i-1) j i (j-1)).
     * apply HB. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. nia.
     * apply HC. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. nia.
Qed.
Lemma grid_step_rank__impossible_shared_branches n u v :
  0 < n -> reachable_basic.step (GridGraph n) u v ->
  v/n + v mod n = u/n + u mod n + 1.
Proof.
  intros Hn [edge Hstep].
  change (u = fst edge /\ v = snd edge /\
    (0 <= u < n*n /\ 0 <= v < n*n /\
      (v=u+n \/ (v=u+1 /\ u/n=v/n))) /\
    0 <= u < n*n /\ 0 <= v < n*n) in Hstep.
  destruct Hstep as (_&_&(Hu&Hv&[Heq|[Heq Hdiv]])&_).
  - subst v.
    replace (u+n) with (u+1*n) by ring.
    rewrite Z.div_add, Z.mod_add by lia. lia.
  - pose proof (Z.div_mod u n ltac:(lia)) as Eu.
    pose proof (Z.div_mod v n ltac:(lia)) as Ev.
    rewrite <- Hdiv in Ev. nia.
Qed.
Lemma path_rank_and_length__impossible_shared_branches n u p v :
  0 < n -> valid_vpath (GridGraph n) u p v ->
  Zlength p = (v/n+v mod n)-(u/n+u mod n)+1 /\
  Forall (fun z => u/n+u mod n <= z/n+z mod n <= v/n+v mod n) p.
Proof.
  intros Hn Hp.
  revert u p v Hp.
  eapply (valid_vpath_ind_n1 (GridGraph n)
    (fun u p v =>
      Zlength p = (v/n+v mod n)-(u/n+u mod n)+1 /\
      Forall (fun z => u/n+u mod n <= z/n+z mod n <= v/n+v mod n) p)).
  - intros u. rewrite Zlength_cons, Zlength_nil.
    split; [lia|constructor; [lia|constructor]].
  - intros u p v w Hp [Hlen Hbounds] Hstep.
    pose proof (grid_step_rank__impossible_shared_branches n v w Hn Hstep) as Hr.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    split; [lia|].
    apply Forall_app. split.
    + apply Forall_forall. intros z Hz.
      pose proof (proj1 (Forall_forall _ _) Hbounds z Hz) as Hzbounds.
      destruct Hzbounds as [Hlo Hhi]. lia.
    + constructor; [|constructor].
      pose proof (valid_vpath_not_nil _ _ _ _ Hp) as Hnonempty.
      assert (Hlength : 0 < Zlength p).
      { rewrite Zlength_correct. destruct p; [contradiction|simpl;lia]. }
      lia.
Qed.
Lemma endpoint_rank__impossible_shared_branches n i j :
  0 < n -> 1<=i -> 1<=j<=n ->
  ((i-1)*n+j-1)/n + ((i-1)*n+j-1) mod n = i+j-2.
Proof.
  intros Hn Hi Hj.
  replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
  rewrite Z.div_add, Z.mod_add by lia.
  rewrite Z.div_small, Z.mod_small by lia. lia.
Qed.
Lemma delta_sum__impossible_shared_branches N t (g : list Z) :
  0 <= t < N ->
  Sum.sum (fun z : Z => 0 <= z < N)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0) = Znth t g 0.
Proof.
  intros Ht.
  rewrite (sum_Z_range_split 0 t N) by lia.
  rewrite (sum_Z_range_split t (t+1) N) by lia.
  assert (Hz1 : Sum.sum (fun z : Z => 0 <= z < t)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0)=0).
  { apply sum_Z_range_eq_zero. intros z Hz.
    destruct (Z.eq_dec z t); [lia|reflexivity]. }
  assert (Hz2 : Sum.sum (fun z : Z => t+1 <= z < N)
    (fun z => if Z.eq_dec z t then Znth z g 0 else 0)=0).
  { apply sum_Z_range_eq_zero. intros z Hz.
    destruct (Z.eq_dec z t); [lia|reflexivity]. }
  rewrite Hz1, Hz2, sum_Z_range_single.
  destruct (Z.eq_dec t t); [lia|contradiction].
Qed.
Lemma union_endpoint_extension__impossible_shared_branches n g p q u v :
  0 <= u < n*n -> 0 <= v < n*n ->
  ~ In u (p++q) -> ~ In v (p++q) ->
  Collected n g (p++[u]) (q++[v]) =
  Collected n g p q + Znth u g 0 +
    (if Z.eq_dec u v then 0 else Znth v g 0).
Proof.
  intros Hu Hv Hnotu Hnotv.
  unfold Collected.
  transitivity (Sum.sum (fun z : Z => 0 <= z < n*n)
    (fun z => (if in_dec Z.eq_dec z (p++q) then Znth z g 0 else 0) +
      (if Z.eq_dec z u then Znth z g 0 else 0) +
      (if Z.eq_dec u v then 0 else
        if Z.eq_dec z v then Znth z g 0 else 0))).
  - apply Sum.sum_ext. intros z Hz.
    assert (Hm : In z ((p++[u])++(q++[v])) <->
      In z (p++q) \/ z=u \/ z=v).
    { repeat rewrite in_app_iff. simpl. intuition congruence. }
    repeat match goal with
    | |- context[if ?decision then _ else _] => destruct decision
    end; subst; try ring; exfalso; intuition congruence.
  - rewrite !Sum.sum_add.
    rewrite delta_sum__impossible_shared_branches by exact Hu.
    destruct (Z.eq_dec u v).
    + rewrite sum_Z_range_zero. lia.
    + rewrite delta_sum__impossible_shared_branches by exact Hv. reflexivity.
Qed.
Lemma step_predecessor__impossible_shared_branches n i j u :
  0<n -> 1<=i<=n -> 1<=j<=n ->
  reachable_basic.step (GridGraph n) u ((i-1)*n+j-1) ->
  (1<i /\ u=(i-2)*n+j-1) \/
  (1<j /\ u=(i-1)*n+j-2).
Proof.
  intros Hn Hi Hj [edge Hstep].
  change (u=fst edge /\ ((i-1)*n+j-1)=snd edge /\
    (0<=u<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=u+n \/
       (((i-1)*n+j-1)=u+1 /\ u/n=((i-1)*n+j-1)/n))) /\
     0<=u<n*n /\ 0<=(i-1)*n+j-1<n*n) in Hstep.
  destruct Hstep as (_&_&(Hu&Hv&[Hdown|[Hright Hrow]])&_).
  - left. split; nia.
  - right.
    assert (Hmod : ((i-1)*n+j-1) mod n=j-1).
    { replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small; lia. }
    pose proof (Z.div_mod u n ltac:(lia)) as Eu.
    pose proof (Z.div_mod ((i-1)*n+j-1) n ltac:(lia)) as Ev.
    pose proof (Z.mod_pos_bound u n Hn) as Hmu.
    rewrite <- Hrow, Hmod in Ev.
    split; nia.
Qed.
Lemma path_last_decomposition__impossible_shared_branches n i j p :
  0<n -> 1<=i<=n -> 1<=j<=n ->
  valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) ->
  (i=1 /\ j=1 /\ p=[0]) \/
  (exists prev, p=prev++[(i-1)*n+j-1] /\
    ((1<i /\ valid_vpath (GridGraph n) 0 prev ((i-2)*n+j-1)) \/
     (1<j /\ valid_vpath (GridGraph n) 0 prev ((i-1)*n+j-2)))).
Proof.
  intros Hn Hi Hj Hp.
  destruct (valid_vpath_inv_n1 _ _ _ _ Hp) as [[Heq Hsingle]|[prev [u [Heq [Hprev Hstep]]]]].
  - left. repeat split; try assumption; nia.
  - right. exists prev. split; [exact Heq|].
    destruct (step_predecessor__impossible_shared_branches n i j u Hn Hi Hj Hstep)
      as [[Hi2 Hu]|[Hj2 Hu]]; subst u; auto.
Qed.
Lemma grid_step_down__impossible_shared_branches n i j :
  0<n -> 1<i<=n -> 1<=j<=n ->
  reachable_basic.step (GridGraph n) ((i-2)*n+j-1) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj.
  exists (((i-2)*n+j-1),((i-1)*n+j-1)).
  change (((i-2)*n+j-1)=((i-2)*n+j-1) /\
    ((i-1)*n+j-1)=((i-1)*n+j-1) /\
    (0<=(i-2)*n+j-1<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=((i-2)*n+j-1)+n \/
       (((i-1)*n+j-1)=((i-2)*n+j-1)+1 /\
        ((i-2)*n+j-1)/n=((i-1)*n+j-1)/n))) /\
    0<=(i-2)*n+j-1<n*n /\ 0<=(i-1)*n+j-1<n*n).
  repeat split; try nia.
Qed.
Lemma grid_step_right__impossible_shared_branches n i j :
  0<n -> 1<=i<=n -> 1<j<=n ->
  reachable_basic.step (GridGraph n) ((i-1)*n+j-2) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj.
  exists (((i-1)*n+j-2),((i-1)*n+j-1)).
  change (((i-1)*n+j-2)=((i-1)*n+j-2) /\
    ((i-1)*n+j-1)=((i-1)*n+j-1) /\
    (0<=(i-1)*n+j-2<n*n /\ 0<=(i-1)*n+j-1<n*n /\
      (((i-1)*n+j-1)=((i-1)*n+j-2)+n \/
       (((i-1)*n+j-1)=((i-1)*n+j-2)+1 /\
        ((i-1)*n+j-2)/n=((i-1)*n+j-1)/n))) /\
    0<=(i-1)*n+j-2<n*n /\ 0<=(i-1)*n+j-1<n*n).
  repeat split; try nia.
  right. split; [ring|].
  replace ((i-1)*n+j-2) with ((j-2)+(i-1)*n) by ring.
  replace ((i-1)*n+j-1) with ((j-1)+(i-1)*n) by ring.
  rewrite !Z.div_add by lia. rewrite !Z.div_small by lia. reflexivity.
Qed.
Lemma new_endpoint_absent__impossible_shared_branches n a b p i j :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=i<=n -> 1<=j<=n ->
  a+b<i+j ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  ~ In ((i-1)*n+j-1) p.
Proof.
  intros Hn Ha Hb Hi Hj Hrank Hp Hin.
  pose proof (path_rank_and_length__impossible_shared_branches n 0 p
    ((a-1)*n+b-1) Hn Hp) as [_ Hbounds].
  pose proof (proj1 (Forall_forall _ _) Hbounds _ Hin) as Hpoint.
  rewrite (endpoint_rank__impossible_shared_branches n a b Hn ltac:(lia) Hb),
    (endpoint_rank__impossible_shared_branches n i j Hn ltac:(lia) Hj) in Hpoint.
  lia.
Qed.
Lemma extend_pair_attainment__impossible_shared_branches n g a b c d i j x y best :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=c<=n -> 1<=d<=n ->
  1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  a+b<i+j -> c+d<x+y -> i+j=x+y ->
  reachable_basic.step (GridGraph n) ((a-1)*n+b-1) ((i-1)*n+j-1) ->
  reachable_basic.step (GridGraph n) ((c-1)*n+d-1) ((x-1)*n+y-1) ->
  TwoPathMaximum n g a b c d best ->
  exists p q,
    valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) /\
    valid_vpath (GridGraph n) 0 q ((x-1)*n+y-1) /\
    Collected n g p q =
      best + Znth ((i-1)*n+j-1) g 0 +
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0).
Proof.
  intros Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hstep1 Hstep2 Hopt.
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [[p q] [[[Hp Hq] Hbest] Hvalue]].
  cbn [fst snd] in *.
  exists (p++[(i-1)*n+j-1]), (q++[(x-1)*n+y-1]).
  split; [eapply valid_vpath_snoc; eauto|].
  split; [eapply valid_vpath_snoc; eauto|].
  rewrite union_endpoint_extension__impossible_shared_branches.
  - rewrite Hvalue.
    destruct (Z.eq_dec ((i-1)*n+j-1) ((x-1)*n+y-1));
    destruct (Z.eq_dec i x); try reflexivity; exfalso; nia.
  - nia.
  - nia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__impossible_shared_branches n a b p i j); eauto.
    + eapply (new_endpoint_absent__impossible_shared_branches n c d q i j); eauto; lia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__impossible_shared_branches n a b p x y); eauto; lia.
    + eapply (new_endpoint_absent__impossible_shared_branches n c d q x y); eauto.
Qed.
Lemma pair_extension_value__impossible_shared_branches n g a b c d i j x y p q :
  0<n -> 1<=a<=n -> 1<=b<=n -> 1<=c<=n -> 1<=d<=n ->
  1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  a+b<i+j -> c+d<x+y -> i+j=x+y ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  valid_vpath (GridGraph n) 0 q ((c-1)*n+d-1) ->
  Collected n g (p++[(i-1)*n+j-1]) (q++[(x-1)*n+y-1]) =
    Collected n g p q + Znth ((i-1)*n+j-1) g 0 +
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0).
Proof.
  intros Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hp Hq.
  rewrite union_endpoint_extension__impossible_shared_branches.
  - destruct (Z.eq_dec ((i-1)*n+j-1) ((x-1)*n+y-1));
    destruct (Z.eq_dec i x); try reflexivity; exfalso; nia.
  - nia.
  - nia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__impossible_shared_branches n a b p i j); eauto.
    + eapply (new_endpoint_absent__impossible_shared_branches n c d q i j); eauto; lia.
  - intros Hin. apply in_app_iff in Hin. destruct Hin as [Hin|Hin].
    + eapply (new_endpoint_absent__impossible_shared_branches n a b p x y); eauto; lia.
    + eapply (new_endpoint_absent__impossible_shared_branches n c d q x y); eauto.
Qed.
Lemma previous_pair__impossible_shared_branches n i j x y p q :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j=x+y -> 2<i+j ->
  valid_vpath (GridGraph n) 0 p ((i-1)*n+j-1) ->
  valid_vpath (GridGraph n) 0 q ((x-1)*n+y-1) ->
  exists a b c d pp qq,
    ((a=i-1 /\ b=j /\ 1<i) \/ (a=i /\ b=j-1 /\ 1<j)) /\
    ((c=x-1 /\ d=y /\ 1<x) \/ (c=x /\ d=y-1 /\ 1<y)) /\
    p=pp++[(i-1)*n+j-1] /\ q=qq++[(x-1)*n+y-1] /\
    valid_vpath (GridGraph n) 0 pp ((a-1)*n+b-1) /\
    valid_vpath (GridGraph n) 0 qq ((c-1)*n+d-1).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag Hrank Hp Hq.
  destruct (path_last_decomposition__impossible_shared_branches n i j p Hn Hi Hj Hp)
    as [(Hi0&Hj0&Hp0)|[pp [Hp0 Hpredp]]]; [lia|].
  destruct (path_last_decomposition__impossible_shared_branches n x y q Hn Hx Hy Hq)
    as [(Hx0&Hy0&Hq0)|[qq [Hq0 Hpredq]]]; [lia|].
  destruct Hpredp as [[Hip Hpp]|[Hjp Hpp]];
    destruct Hpredq as [[Hxq Hqq]|[Hyq Hqq]].
  - exists (i-1),j,(x-1),y,pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [left|left]; repeat split; lia.
  - exists (i-1),j,x,(y-1),pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [left|right]; repeat split; lia.
  - exists i,(j-1),(x-1),y,pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [right|left]; repeat split; lia.
  - exists i,(j-1),x,(y-1),pp,qq.
    repeat split; try assumption;
      try solve [replace (i-1-1) with (i-2) by lia; assumption];
      try solve [replace (x-1-1) with (x-2) by lia; assumption];
      try solve [replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring; assumption];
      try solve [replace ((x-1)*n+(y-1)-1) with ((x-1)*n+y-2) by ring; assumption];
      [right|right]; repeat split; lia.
Qed.
Lemma origin_collected__impossible_shared_branches n g :
  0<n -> Collected n g [0] [0] = Znth 0 g 0.
Proof.
  intros Hn. unfold Collected.
  transitivity (Sum.sum (fun z:Z => 0<=z<n*n)
    (fun z => if Z.eq_dec z 0 then Znth z g 0 else 0)).
  - apply Sum.sum_ext. intros z Hz. simpl.
    destruct (Z.eq_dec z 0); subst;
      repeat match goal with |- context[if ?decision then _ else _] => destruct decision end;
      try reflexivity; exfalso; simpl in *; intuition congruence.
  - apply delta_sum__impossible_shared_branches. nia.
Qed.
Lemma origin_maximum__impossible_shared_branches n g :
  0<n -> TwoPathMaximum n g 1 1 1 1 (Znth 0 g 0).
Proof.
  intros Hn.
  assert (Hpath : forall p, valid_vpath (GridGraph n) 0 p 0 -> p=[0]).
  { intros p Hp.
    pose proof (path_last_decomposition__impossible_shared_branches n 1 1 p Hn
      ltac:(lia) ltac:(lia) Hp) as [(Hi&Hj&Heq)|[pp [Heq [[Hbad Hpp]|[Hbad Hpp]]]]];
      try lia; assumption. }
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
  exists ([0],[0]). cbn [fst snd].
  replace ((1-1)*n+1-1) with 0 by ring.
  split.
  - split.
    + split; apply valid_vpath_empty.
    + intros [p q] [Hp Hq]. cbn [fst snd] in *.
      rewrite (Hpath p Hp), (Hpath q Hq). lia.
  - apply origin_collected__impossible_shared_branches. assumption.
Qed.
Lemma predecessor_choice_step__impossible_shared_branches n i j a b :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=a<=n -> 1<=b<=n ->
  ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) ->
  reachable_basic.step (GridGraph n) ((a-1)*n+b-1) ((i-1)*n+j-1).
Proof.
  intros Hn Hi Hj Ha Hb [[-> ->]|[-> ->]].
  - replace (i-1-1) with (i-2) by lia.
    apply grid_step_down__impossible_shared_branches; lia.
  - replace ((i-1)*n+(j-1)-1) with ((i-1)*n+j-2) by ring.
    apply grid_step_right__impossible_shared_branches; lia.
Qed.
Lemma two_path_upper__impossible_shared_branches n g a b c d value p q :
  TwoPathMaximum n g a b c d value ->
  valid_vpath (GridGraph n) 0 p ((a-1)*n+b-1) ->
  valid_vpath (GridGraph n) 0 q ((c-1)*n+d-1) ->
  Collected n g p q <= value.
Proof.
  intros Hopt Hp Hq.
  unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset in Hopt.
  destruct Hopt as [pq [[Hlegal Hbound] Hvalue]].
  specialize (Hbound (p,q) (conj Hp Hq)).
  cbn [fst snd] in Hbound. rewrite Hvalue in Hbound. exact Hbound.
Qed.
Lemma four_predecessor_recurrence__impossible_shared_branches
    n g i j x y (f : Z -> Z -> Z -> Z -> Z) best :
  0<n -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j=x+y ->
  let C := fun a b c d =>
    ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) /\
    ((c=x-1 /\ d=y) \/ (c=x /\ d=y-1)) in
  (forall a b c d, C a b c d -> 0<=f a b c d) ->
  (forall a b c d, C a b c d -> f a b c d<=best) ->
  (exists a b c d, C a b c d /\ f a b c d=best) ->
  (forall a b c d, C a b c d ->
    (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) ->
    TwoPathMaximum n g a b c d (f a b c d)) ->
  (forall a b c d, C a b c d ->
    ~ (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) -> f a b c d=0) ->
  TwoPathMaximum n g i j x y
    (best+Znth ((i-1)*n+j-1) g 0+
      (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0)).
Proof.
  intros Hn Hi Hj Hx Hy Hdiag.
  cbn zeta.
  set (C := fun a b c d : Z =>
    ((a=i-1 /\ b=j) \/ (a=i /\ b=j-1)) /\
    ((c=x-1 /\ d=y) \/ (c=x /\ d=y-1))).
  intros Hnonneg Hbound Hattains Hsem Hzero.
  destruct (Z.eq_dec (i+j) 2) as [Hstart|Hnotstart].
  - assert (i=1 /\ j=1 /\ x=1 /\ y=1) as (->&->&->&->) by lia.
    destruct Hattains as (a&b&c&d&HC&Hbest).
    assert (Hbad : ~(1<=a /\ 1<=b /\ 1<=c /\ 1<=d)).
    { unfold C in HC. intuition lia. }
    pose proof (Hzero a b c d HC Hbad) as Hz.
    assert (Hbestzero : best=0) by lia. rewrite Hbestzero.
    replace ((1-1)*n+1-1) with 0 by ring.
    destruct (Z.eq_dec 1 1); [|contradiction].
    replace (0+Znth 0 g 0+0) with (Znth 0 g 0) by ring.
    apply origin_maximum__impossible_shared_branches. assumption.
  - assert (Hrank : 2<i+j) by lia.
    assert (Hfallback : exists a b c d, C a b c d /\
      (1<=a /\ 1<=b /\ 1<=c /\ 1<=d)).
    { destruct (Z_le_gt_dec i 1); destruct (Z_le_gt_dec x 1).
      - exists i,(j-1),x,(y-1). unfold C. repeat split; auto; lia.
      - exists i,(j-1),(x-1),y. unfold C. repeat split; auto; lia.
      - exists (i-1),j,x,(y-1). unfold C. repeat split; auto; lia.
      - exists (i-1),j,(x-1),y. unfold C. repeat split; auto; lia. }
    assert (Hgood : exists a b c d, C a b c d /\
      (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) /\ f a b c d=best).
    { destruct Hattains as (a&b&c&d&HC&Hbest).
      destruct (classic (1<=a /\ 1<=b /\ 1<=c /\ 1<=d)) as [Hpos|Hbad].
      - exists a,b,c,d. auto.
      - pose proof (Hzero a b c d HC Hbad) as Hz.
        destruct Hfallback as (a'&b'&c'&d'&HC'&Hpos').
        pose proof (Hnonneg a' b' c' d' HC') as Hlow.
        pose proof (Hbound a' b' c' d' HC') as Hhigh.
        exists a',b',c',d'. split; [exact HC'|]. split; [exact Hpos'|lia]. }
    destruct Hgood as (a&b&c&d&HC&Hpos&Hbest).
    assert (Ha : 1<=a<=n) by (unfold C in HC; intuition lia).
    assert (Hb : 1<=b<=n) by (unfold C in HC; intuition lia).
    assert (Hc : 1<=c<=n) by (unfold C in HC; intuition lia).
    assert (Hd : 1<=d<=n) by (unfold C in HC; intuition lia).
    assert (Hab : a+b<i+j) by (unfold C in HC; intuition lia).
    assert (Hcd : c+d<x+y) by (unfold C in HC; intuition lia).
    pose proof (Hsem a b c d HC Hpos) as Hopt.
    rewrite Hbest in Hopt.
    pose proof (predecessor_choice_step__impossible_shared_branches n i j a b
      Hn Hi Hj Ha Hb (proj1 HC)) as Hstep1.
    pose proof (predecessor_choice_step__impossible_shared_branches n x y c d
      Hn Hx Hy Hc Hd (proj2 HC)) as Hstep2.
    destruct (extend_pair_attainment__impossible_shared_branches n g a b c d i j x y best
      Hn Ha Hb Hc Hd Hi Hj Hx Hy Hab Hcd Hdiag Hstep1 Hstep2 Hopt)
      as (p&q&Hp&Hq&Hvalue).
    unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
    exists (p,q). cbn [fst snd].
    split; [split; [exact (conj Hp Hq)|]|exact Hvalue].
    intros [r s] [Hr Hs]. cbn [fst snd] in *.
    destruct (previous_pair__impossible_shared_branches n i j x y r s
      Hn Hi Hj Hx Hy Hdiag Hrank Hr Hs)
      as (aa&bb&cc&dd&rr&ss&Hchoice1&Hchoice2&Hre&Hse&Hrr&Hss).
    assert (HCprev : C aa bb cc dd) by (unfold C; intuition).
    assert (Hppos : 1<=aa /\ 1<=bb /\ 1<=cc /\ 1<=dd) by (intuition lia).
    pose proof (Hsem aa bb cc dd HCprev Hppos) as Hprevopt.
    pose proof (two_path_upper__impossible_shared_branches n g aa bb cc dd
      (f aa bb cc dd) rr ss Hprevopt Hrr Hss) as Hweightprev.
    pose proof (Hbound aa bb cc dd HCprev) as Hboundprev.
    subst r s.
    rewrite (pair_extension_value__impossible_shared_branches n g aa bb cc dd
      i j x y rr ss Hn ltac:(intuition lia) ltac:(intuition lia)
      ltac:(intuition lia) ltac:(intuition lia) Hi Hj Hx Hy
      ltac:(intuition lia) ltac:(intuition lia) Hdiag Hrr Hss).
    rewrite Hvalue. lia.
Qed.
Lemma nth_nonnegative__impossible_shared_branches l k :
 Forall (Z.le 0) l -> 0<=Znth k l 0.
Proof.
 intros Hl. unfold Znth.
 destruct (lt_dec (Z.to_nat k) (length l)) as [H|H].
 - rewrite Forall_forall in Hl. apply Hl. apply nth_In. exact H.
 - rewrite nth_overflow by lia. lia.
Qed.
Lemma optimum_unique__impossible_shared_branches n g i j x y a b :
 TwoPathMaximum n g i j x y a -> TwoPathMaximum n g i j x y b -> a=b.
Proof.
 unfold TwoPathMaximum, max_value_of_subset, max_object_of_subset.
 intros [p [[Hp Hpa] Ha]] [q [[Hq Hqb] Hb]].
 specialize (Hpa q Hq). specialize (Hqb p Hp).
 rewrite Ha,Hb in *. lia.
Qed.
Lemma table_recurrence__impossible_shared_branches n g l U i j x y :
 0<n -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
 i+j=x+y -> (((i*(n+1)+j)*(n+1)+x)*(n+1)+y)<U ->
 GridTableProgress n g l U -> Forall (Z.le 0) l ->
 let f := fun a b c d => Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0 in
 f i j x y =
 Z.max (Z.max (f (i-1) j (x-1) y) (f (i-1) j x (y-1)))
       (Z.max (f i (j-1) (x-1) y) (f i (j-1) x (y-1))) +
 Znth ((i-1)*n+j-1) g 0 +
 (if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0).
Proof.
 intros Hn Hi Hj Hx Hy Hdiag HU HG HL.
 cbn zeta.
 set (f := fun a b c d => Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0).
 set (A:=f (i-1) j (x-1) y).
 set (B:=f (i-1) j x (y-1)).
 set (C:=f i (j-1) (x-1) y).
 set (D:=f i (j-1) x (y-1)).
 set (best:=Z.max (Z.max A B) (Z.max C D)).
 assert (HA:A<=best) by (unfold best; pose proof (Z.le_max_l A B); pose proof (Z.le_max_l (Z.max A B) (Z.max C D)); lia).
 assert (HB:B<=best) by (unfold best; pose proof (Z.le_max_r A B); pose proof (Z.le_max_l (Z.max A B) (Z.max C D)); lia).
 assert (HC:C<=best) by (unfold best; pose proof (Z.le_max_l C D); pose proof (Z.le_max_r (Z.max A B) (Z.max C D)); lia).
 assert (HD:D<=best) by (unfold best; pose proof (Z.le_max_r C D); pose proof (Z.le_max_r (Z.max A B) (Z.max C D)); lia).
 assert (HR: TwoPathMaximum n g i j x y
  (best+Znth ((i-1)*n+j-1) g 0+(if Z.eq_dec i x then 0 else Znth ((x-1)*n+y-1) g 0))).
 {
 eapply (four_predecessor_recurrence__impossible_shared_branches n g i j x y f best); try eassumption.
 - intros a b c d Hchoice. unfold f. apply nth_nonnegative__impossible_shared_branches. exact HL.
 - intros a b c d [[(->&->)|(->&->)] [(->&->)|(->&->)]]; assumption.
 - unfold best. destruct (Z.max_dec (Z.max A B) (Z.max C D)) as [E|E]; rewrite E;
   [destruct (Z.max_dec A B) as [E'|E']|destruct (Z.max_dec C D) as [E'|E']]; rewrite E'.
   + exists (i-1),j,(x-1),y. repeat split; auto.
   + exists (i-1),j,x,(y-1). repeat split; auto.
   + exists i,(j-1),(x-1),y. repeat split; auto.
   + exists i,(j-1),x,(y-1). repeat split; auto.
 - intros a b c d Hchoice Hpos.
   assert (Hbounds:0<=a<=n /\ 0<=b<=n /\ 0<=c<=n /\ 0<=d<=n) by (destruct Hchoice as [H1 H2]; intuition lia).
   pose proof (HG a b c d ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Hsem].
   apply Hsem. split; [tauto|]. split; [tauto|]. split; [tauto|]. split; [tauto|].
   split; [destruct Hchoice as [H1 H2]; intuition lia|].
   destruct Hchoice as [H1 H2]; intuition subst; nia.
 - intros a b c d Hchoice Hbad.
   assert (Hbounds:0<=a<=n /\ 0<=b<=n /\ 0<=c<=n /\ 0<=d<=n) by (destruct Hchoice as [H1 H2]; intuition lia).
   pose proof (HG a b c d ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Hz _].
   apply Hz. destruct (Z.eq_dec a 0); [auto|]. destruct (Z.eq_dec b 0); [auto|].
   destruct (Z.eq_dec c 0); [auto|]. destruct (Z.eq_dec d 0); [auto|]. exfalso. apply Hbad. lia.
 }
 pose proof (HG i j x y ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Hsem].
 specialize (Hsem ltac:(repeat split; assumption || lia)).
 apply (optimum_unique__impossible_shared_branches n g i j x y); assumption.
Qed.
Lemma max_cross_bound__impossible_shared_branches a b c d e f :
 c=b -> d<=b ->
 Z.max (Z.max a b) (Z.max c d) <= Z.max (Z.max e f) (Z.max a b).
Proof.
 intros -> Hd.
 apply Z.max_lub.
 - apply Z.le_max_r.
 - apply Z.max_lub; pose proof (Z.le_max_r (Z.max e f) (Z.max a b));
   pose proof (Z.le_max_r a b); lia.
Qed.
Lemma cross_dominates_left__impossible_shared_branches n g l U i j :
 0<n -> 2<=i<=n -> 1<=j<=n ->
 ((i*(n+1)+j)*(n+1)+i)*(n+1)+j <= U ->
 GridTableProgress n g l U -> Forall (Z.le 0) l -> Forall (Z.le 0) g ->
 let f := fun a b c d => Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0 in
 f i (j-1) i (j-1) <= f (i-1) j i (j-1).
Proof.
 intros Hn Hi Hj HU HG HL HGL. cbn zeta.
 set (f:=fun a b c d=>Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0).
 assert (Hz: forall a b c d, 0<=a<=n -> 0<=b<=n -> 0<=c<=n -> 0<=d<=n ->
   (a=0 \/ b=0 \/ c=0 \/ d=0) -> f a b c d=0).
 { intros a b c d Ha Hb Hc Hd Hzero. unfold f.
   apply (proj1 (HG a b c d Ha Hb Hc Hd)). tauto. }
 assert (HD:forall k:nat, 1<=Z.of_nat k<=j ->
   f i (Z.of_nat k-1) i (Z.of_nat k-1) <= f (i-1) (Z.of_nat k) i (Z.of_nat k-1)).
 {
 induction k as [|k IH].
 - cbn. lia.
 - destruct k as [|k'].
   + cbn. rewrite (Hz i 0 i 0) by (lia || tauto).
     rewrite (Hz (i-1) 1 i 0) by (lia || tauto). lia.
   + intros Hk.
     rewrite !Nat2Z.inj_succ in Hk.
     set (m:=Z.of_nat (S k')) in *.
     assert (Hm:1<=m /\ m+1<=j) by (subst m; rewrite Nat2Z.inj_succ; pose proof (Nat2Z.is_nonneg k'); lia).
     specialize (IH ltac:(lia)).
     rewrite (Nat2Z.inj_succ (S k')). fold m. replace (Z.succ m) with (m+1) by lia. replace (m+1-1) with m by lia.
     pose proof (table_recurrence__impossible_shared_branches n g l U i m i m
        Hn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia) HG HL) as RD.
     pose proof (table_recurrence__impossible_shared_branches n g l U (i-1) (m+1) i m
        Hn ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia) HG HL) as RB.
     change (f i m i m =
       Z.max (Z.max (f (i-1) m (i-1) m) (f (i-1) m i (m-1)))
             (Z.max (f i (m-1) (i-1) m) (f i (m-1) i (m-1)))+
       Znth ((i-1)*n+m-1) g 0+(if Z.eq_dec i i then 0 else Znth ((i-1)*n+m-1) g 0)) in RD.
     replace (i-1-1) with (i-2) in RB by lia.
     replace (m+1-1) with m in RB by lia.
     change (f (i-1) (m+1) i m =
       Z.max (Z.max (f (i-2) (m+1) (i-1) m) (f (i-2) (m+1) i (m-1)))
             (Z.max (f (i-1) m (i-1) m) (f (i-1) m i (m-1)))+
       Znth ((i-2)*n+(m+1)-1) g 0+
       (if Z.eq_dec (i-1) i then 0 else Znth ((i-1)*n+m-1) g 0)) in RB.
     assert (HC:f i (m-1) (i-1) m=f (i-1) m i (m-1)).
     { destruct (Z.eq_dec m 1) as [->|Hm1].
       - rewrite (Hz i (1-1) (i-1) 1) by (lia || tauto).
         rewrite (Hz (i-1) 1 i (1-1)) by (lia || tauto). reflexivity.
       - apply (max_swap__impossible_shared_branches n g i (m-1) (i-1) m).
         + apply (proj2 (HG i (m-1) (i-1) m ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
           repeat split; try lia; nia.
         + apply (proj2 (HG (i-1) m i (m-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))).
           repeat split; try lia; nia. }
     pose proof (max_cross_bound__impossible_shared_branches
       (f (i-1) m (i-1) m) (f (i-1) m i (m-1))
       (f i (m-1) (i-1) m) (f i (m-1) i (m-1))
       (f (i-2) (m+1) (i-1) m) (f (i-2) (m+1) i (m-1)) HC IH) as HB.
     pose proof (nth_nonnegative__impossible_shared_branches g ((i-2)*n+(m+1)-1) HGL).
     destruct (Z.eq_dec i i); [|contradiction].
     destruct (Z.eq_dec (i-1) i); [lia|].
     lia.
 }
 specialize (HD (Z.to_nat j) ltac:(rewrite Z2Nat.id by lia; lia)).
 rewrite Z2Nat.id in HD by lia. exact HD.
Qed.
Lemma branch11_false__impossible_shared_branches n g l i j :
 0<n -> 1<=i<=n -> 1<=j<=n ->
 GridTableProgress n g l (((i*(n+1)+j)*(n+1)+i)*(n+1)+j) ->
 Forall (Z.le 0) l -> Forall (Z.le 0) g ->
 let f:=fun a b c d=>Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0 in
 f (i-1) j i (j-1)>f (i-1) j (i-1) j ->
 f i (j-1) i (j-1)>f (i-1) j i (j-1) -> False.
Proof.
 intros Hn Hi Hj HG HL HGL. cbn zeta.
 set (f:=fun a b c d=>Znth (((a*(n+1)+b)*(n+1)+c)*(n+1)+d) l 0).
 intros HB HD.
 change (f (i-1) j i (j-1)>f (i-1) j (i-1) j) in HB.
 change (f i (j-1) i (j-1)>f (i-1) j i (j-1)) in HD.
 assert (Hz: forall a b c d, 0<=a<=n -> 0<=b<=n -> 0<=c<=n -> 0<=d<=n ->
   (a=0 \/ b=0 \/ c=0 \/ d=0) -> f a b c d=0).
 { intros a b c d Ha Hb Hc Hd Hzero. unfold f.
   apply (proj1 (HG a b c d Ha Hb Hc Hd)). tauto. }
 destruct (Z.eq_dec i 1) as [->|Hi1].
 - change (f 0 j 1 (j-1)>f 0 j 0 j) in HB.
   pose proof (Hz 0 j 1 (j-1) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tauto)) as HZB.
   pose proof (Hz 0 j 0 j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tauto)) as HZA.
   lia.
 - destruct (Z.eq_dec j 1) as [->|Hj1].
   + change (f i 0 i 0>f (i-1) 1 i 0) in HD.
     pose proof (Hz i 0 i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tauto)) as HZD.
     pose proof (Hz (i-1) 1 i 0 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(tauto)) as HZB.
     lia.
   + pose proof (cross_dominates_left__impossible_shared_branches n g l
       (((i*(n+1)+j)*(n+1)+i)*(n+1)+j) i j
       Hn ltac:(lia) Hj ltac:(lia) HG HL HGL) as Hdom.
     change (f i (j-1) i (j-1)<=f (i-1) j i (j-1)) in Hdom. lia.
Qed.
Lemma small_n__index_and_control n :
  1 <= n <= 9 ->
  n=1 \/ n=2 \/ n=3 \/ n=4 \/ n=5 \/ n=6 \/ n=7 \/ n=8 \/ n=9.
Proof. lia. Qed.
Lemma skip_unsynchronized__index_and_control n g values i j x y :
  1<=n<=9 -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n -> 1<=y<=n ->
  i+j<>x+y ->
  GridTableProgress n g values (((i*(n+1)+j)*(n+1)+x)*(n+1)+y) ->
  GridTableProgress n g values (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)).
Proof.
  intros Hn Hi Hj Hx Hy Hneq Hprogress.
  unfold GridTableProgress in *.
  intros a b c d Ha Hb Hc Hd.
  specialize (Hprogress a b c d Ha Hb Hc Hd).
  cbn zeta in *. destruct Hprogress as [Hz Hdone].
  split.
  - intros H. apply Hz. destruct H as [H|[H|[H|[H|[H|H]]]]]; try solve [tauto]; right; right; right; right; right; lia.
  - intros (Hapos & Hbpos & Hcpos & Hdpos & Heq & Hlt).
    apply Hdone. repeat split; try assumption.
    assert (Hsame : a<>i \/ b<>j \/ c<>x \/ d<>y).
    { destruct (Z.eq_dec a i), (Z.eq_dec b j), (Z.eq_dec c x), (Z.eq_dec d y); subst; tauto. }
    destruct (small_n__index_and_control n Hn) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.
Lemma skip_y__index_and_control n g values i j x :
  1<=n<=9 -> 1<=i<=n -> 1<=j<=n -> 1<=x<=n ->
  GridTableProgress n g values (((i*(n+1)+j)*(n+1)+x)*(n+1)+(n+1)) ->
  GridTableProgress n g values (((i*(n+1)+j)*(n+1)+(x+1))*(n+1)+1).
Proof.
  intros Hn Hi Hj Hx Hprogress.
  unfold GridTableProgress in *.
  intros a b c d Ha Hb Hc Hd.
  specialize (Hprogress a b c d Ha Hb Hc Hd).
  cbn zeta in *. destruct Hprogress as [Hz Hdone]. split.
  - intros H. apply Hz. destruct H as [H|[H|[H|[H|[H|H]]]]]; try solve [tauto]; right; right; right; right; right; nia.
  - intros (Hapos & Hbpos & Hcpos & Hdpos & Heq & Hlt).
    apply Hdone. repeat split; try assumption.
    destruct (small_n__index_and_control n Hn) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.
Lemma skip_x__index_and_control n g values i j :
  1<=n<=9 -> 1<=i<=n -> 1<=j<=n ->
  GridTableProgress n g values (((i*(n+1)+j)*(n+1)+(n+1))*(n+1)+1) ->
  GridTableProgress n g values (((i*(n+1)+(j+1))*(n+1)+1)*(n+1)+1).
Proof.
  intros Hn Hi Hj Hprogress.
  unfold GridTableProgress in *.
  intros a b c d Ha Hb Hc Hd.
  specialize (Hprogress a b c d Ha Hb Hc Hd).
  cbn zeta in *. destruct Hprogress as [Hz Hdone]. split.
  - intros H. apply Hz. destruct H as [H|[H|[H|[H|[H|H]]]]]; try solve [tauto]; right; right; right; right; right; nia.
  - intros (Hapos & Hbpos & Hcpos & Hdpos & Heq & Hlt).
    apply Hdone. repeat split; try assumption.
    destruct (small_n__index_and_control n Hn) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.
Lemma skip_j__index_and_control n g values i :
  1<=n<=9 -> 1<=i<=n ->
  GridTableProgress n g values (((i*(n+1)+(n+1))*(n+1)+1)*(n+1)+1) ->
  GridTableProgress n g values ((((i+1)*(n+1)+1)*(n+1)+1)*(n+1)+1).
Proof.
  intros Hn Hi Hprogress.
  unfold GridTableProgress in *.
  intros a b c d Ha Hb Hc Hd.
  specialize (Hprogress a b c d Ha Hb Hc Hd).
  cbn zeta in *. destruct Hprogress as [Hz Hdone]. split.
  - intros H. apply Hz. destruct H as [H|[H|[H|[H|[H|H]]]]]; try solve [tauto]; right; right; right; right; right; nia.
  - intros (Hapos & Hbpos & Hcpos & Hdpos & Heq & Hlt).
    apply Hdone. repeat split; try assumption.
    destruct (small_n__index_and_control n Hn) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.
Lemma forall_lookup__first_add_safety_a {A : Type} (P : A -> Prop)
  (l : list A) (d : A) (i : Z) :
  Forall P l -> P d -> P (Znth i l d).
Proof.
  intros HF Hd. unfold Znth.
  generalize (Z.to_nat i). intros k. revert k.
  induction HF; intros [|k]; simpl; auto.
Qed.
Lemma znth_bound__first_add_safety_b (l : list Z) (b i : Z) :
  0 <= b -> Forall (Z.le 0) l -> Forall (Z.ge b) l ->
  0 <= Znth i l 0 <= b.
Proof.
  intros Hb Hl Hu.
  unfold Znth.
  generalize (Z.to_nat i) as k.
  revert Hl Hu.
  induction l as [|a l IH]; intros Hl Hu k.
  - destruct k; simpl; lia.
  - inversion Hl; inversion Hu; subst.
    destruct k; simpl; [lia | eapply IH; eauto].
Qed.
Lemma Forall_nth_default__second_add_safety_a {A : Type}
 (P : A -> Prop) (l : list A) (d : A) :
 Forall P l -> P d -> forall k, P (nth k l d).
Proof.
 intros H Hd. induction H; intros k; destruct k; simpl; auto.
Qed.
Lemma Znth_bounds__second_add_safety_a (l : list Z) (b i : Z) :
 0 <= b -> Forall (Z.le 0) l -> Forall (Z.ge b) l ->
 0 <= Znth i l 0 <= b.
Proof.
 intros Hb Hl Hu. unfold Znth. split.
 - apply Forall_nth_default__second_add_safety_a; auto; lia.
 - pose proof (Forall_nth_default__second_add_safety_a (Z.ge b) l 0 Hu ltac:(lia) (Z.to_nat i)); lia.
Qed.
Lemma forall_Znth_default__second_add_safety_b :
  forall (P : Z -> Prop) l d i,
    Forall P l -> P d -> P (Znth i l d).
Proof.
  intros P l d i H Hd. unfold Znth.
  generalize (Z.to_nat i). induction H; intros k; destruct k; simpl; auto.
Qed.

(* Ignore the padding after column n in each physical row of width nine. *)
Definition GridEntries (n : Z) (rows : list (list Z)) : list Z :=
  map (fun z => Znth (z mod n) (Znth (z / n) rows []) 0) (Zrange 0 (n*n)).

(* Valid states preceding the cursor contain the mathematical optimum for
   the corresponding endpoints. Other cells may still contain entry data. *)
Definition GridDiagonalProgress (n : Z) (g : list Z)
    (table : list (list (list Z))) (step first second : Z) : Prop :=
  forall rank a b,
    2 <= rank <= 2*n -> 1 <= a <= n -> 1 <= rank-a <= n ->
    1 <= b <= n -> 1 <= rank-b <= n ->
    (rank < step \/ rank = step /\ (a < first \/ a = first /\ b < second)) ->
    let value := Znth b (Znth a (Znth rank table []) []) 0 in
    0 <= value <= 60 * (rank-1) /\
    TwoPathMaximum n g a (rank-a) b (rank-b) value.

(* A missing endpoint contributes zero to the predecessor maximum. These
   indices are interpreted on the specified earlier diagonal. *)
Definition GridPreviousValue (table : list (list (list Z))) (rank a b : Z) : Z :=
  if andb (andb (0 <? a) (a <? rank)) (andb (0 <? b) (b <? rank))
  then Znth b (Znth a (Znth rank table []) []) 0
  else 0.

(* Projection preserves lookup at every active row and column. *)
Lemma grid_entries_at n rows r c :
  0 < n -> 0 <= r < n -> 0 <= c < n ->
  Znth (r*n+c) (GridEntries n rows) 0 = Znth c (Znth r rows []) 0.
Proof.
  intros Hn Hr Hc.
  assert (Hlen : forall count low,
      length (Zrange_aux low count) = count).
  { induction count; intros; simpl; [reflexivity | rewrite IHcount; reflexivity]. }
  assert (Hnth : forall count low i, (i < count)%nat ->
      nth i (Zrange_aux low count) 0 = low + Z.of_nat i).
  { induction count as [|count IH]; intros low [|i] Hi; simpl in *; try lia.
    rewrite IH by lia. lia. }
  assert (Hidx : 0 <= r*n+c < n*n) by nia.
  unfold GridEntries.
  rewrite (Znth_map _ _ _ 0 0).
  - assert (Hlookup : Znth (r*n+c) (Zrange 0 (n*n)) 0 = r*n+c).
    { unfold Znth, Zrange. rewrite Z.sub_0_r, Hnth; lia. }
    rewrite Hlookup.
    replace (r*n+c) with (c+r*n) by ring.
    rewrite Z.div_add, Z.mod_add by lia.
    rewrite Z.div_small, Z.mod_small by lia.
    now rewrite Z.add_0_l.
  - unfold Zrange. rewrite Zlength_correct, Hlen. lia.
Qed.


From Stdlib Require Import Bool.Bool.
Lemma grid_previous_bound__cell_transition n g table step first second a b :
  2 <= step <= 2*n ->
  0 <= a <= n -> 0 <= step-1-a <= n ->
  0 <= b <= n -> 0 <= step-1-b <= n ->
  GridDiagonalProgress n g table step first second ->
  (0 <= GridPreviousValue table (step-1) a b <= 60*(step-2)) /\
  (1 <= a /\ 1 <= step-1-a /\ 1 <= b /\ 1 <= step-1-b ->
    TwoPathMaximum n g a (step-1-a) b (step-1-b)
      (GridPreviousValue table (step-1) a b)) /\
  (~ (1 <= a /\ 1 <= step-1-a /\ 1 <= b /\ 1 <= step-1-b) ->
    GridPreviousValue table (step-1) a b = 0).
Proof.
  intros Hstep Ha Hca Hb Hcb Hprogress.
  unfold GridPreviousValue.
  destruct (andb (andb (0 <? a) (a <? step-1))
                 (andb (0 <? b) (b <? step-1))) eqn:Hguard.
  - repeat rewrite Bool.andb_true_iff in Hguard.
    destruct Hguard as [[Ha0 Hca0] [Hb0 Hcb0]].
    apply Z.ltb_lt in Ha0, Hca0, Hb0, Hcb0.
    specialize (Hprogress (step-1) a b ltac:(lia) ltac:(lia)
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia)).
    replace (step-2) with (step-1-1) by lia.
    split; [exact (proj1 Hprogress) | split; [intros _; exact (proj2 Hprogress) |]].
    intros Hbad. exfalso. apply Hbad. repeat split; lia.
  - split; [lia | split; [|intros _; reflexivity]].
    intros (Ha0 & Hca0 & Hb0 & Hcb0).
    assert (Hyes : andb (andb (0 <? a) (a <? step-1))
                        (andb (0 <? b) (b <? step-1)) = true).
    { repeat rewrite Bool.andb_true_iff. repeat split; apply Z.ltb_lt; lia. }
    congruence.
Qed.
Lemma grid_diagonal_write__cell_transition n g table step first second best :
  1 <= n <= 9 ->
  2 <= step <= 2*n ->
  1 <= first <= n -> 1 <= step-first <= n ->
  1 <= second <= n -> 1 <= step-second <= n ->
  Zlength table = 2*n+1 ->
  Zlength (Znth step table []) = 10 ->
  Zlength (Znth first (Znth step table []) []) = 10 ->
  0 <= Znth ((first-1)*n+(step-first)-1) g 0 <= 30 ->
  0 <= Znth ((second-1)*n+(step-second)-1) g 0 <= 30 ->
  best =
    Z.max (Z.max (Z.max (GridPreviousValue table (step-1) (first-1) (second-1))
                       (GridPreviousValue table (step-1) (first-1) second))
                 (GridPreviousValue table (step-1) first (second-1)))
          (GridPreviousValue table (step-1) first second) ->
  GridDiagonalProgress n g table step first second ->
  GridDiagonalProgress n g
    (replace_Znth step
      (replace_Znth first
        (replace_Znth second
          (best + Znth ((first-1)*n+(step-first)-1) g 0 +
           (if Z.eq_dec first second then 0
            else Znth ((second-1)*n+(step-second)-1) g 0))
          (Znth first (Znth step table []) []))
        (Znth step table [])) table)
    step first (second+1).
Proof.
  intros Hn Hstep Hfirst Hfc Hsecond Hsc Htab Hplane Hrow Hscore1 Hscore2 Hbest Hprogress.
  pose (f := fun a (_ : Z) b (_ : Z) => GridPreviousValue table (step-1) a b).
  pose (C := fun a b c d : Z =>
    ((a=first-1 /\ b=step-first) \/ (a=first /\ b=step-first-1)) /\
    ((c=second-1 /\ d=step-second) \/ (c=second /\ d=step-second-1))).
  assert (Hpred : forall a b c d, C a b c d ->
    (0 <= f a b c d <= 60*(step-2)) /\
    ((1<=a /\ 1<=b /\ 1<=c /\ 1<=d) ->
      TwoPathMaximum n g a b c d (f a b c d)) /\
    (~ (1<=a /\ 1<=b /\ 1<=c /\ 1<=d) -> f a b c d = 0)).
  { intros a b c d HC.
    assert (Hb : b = step-1-a) by (unfold C in HC; intuition lia).
    assert (Hd : d = step-1-c) by (unfold C in HC; intuition lia).
    subst b d. unfold f.
    apply (grid_previous_bound__cell_transition n g table step first second);
      try assumption; unfold C in HC; intuition lia. }
  assert (HC1 : C (first-1) (step-first) (second-1) (step-second)) by (unfold C; auto).
  assert (HC2 : C (first-1) (step-first) second (step-second-1)) by (unfold C; auto).
  assert (HC3 : C first (step-first-1) (second-1) (step-second)) by (unfold C; auto).
  assert (HC4 : C first (step-first-1) second (step-second-1)) by (unfold C; auto).
  assert (Hmax : forall a b c d, C a b c d -> f a b c d <= best).
  { intros a b c d HC. unfold C in HC.
    destruct HC as [[(->&->)|(->&->)] [(->&->)|(->&->)]];
      unfold f; rewrite Hbest.
    - eapply Z.le_trans; [|apply Z.le_max_l].
      eapply Z.le_trans; [|apply Z.le_max_l]. apply Z.le_max_l.
    - eapply Z.le_trans; [|apply Z.le_max_l].
      eapply Z.le_trans; [|apply Z.le_max_l]. apply Z.le_max_r.
    - eapply Z.le_trans; [|apply Z.le_max_l]. apply Z.le_max_r.
    - apply Z.le_max_r. }
  assert (HB : 0 <= best <= 60*(step-2)).
  { pose proof (proj1 (Hpred _ _ _ _ HC1)) as H1.
    pose proof (proj1 (Hpred _ _ _ _ HC2)) as H2.
    pose proof (proj1 (Hpred _ _ _ _ HC3)) as H3.
    pose proof (proj1 (Hpred _ _ _ _ HC4)) as H4.
    split.
    - eapply Z.le_trans; [exact (proj1 H1)|exact (Hmax _ _ _ _ HC1)].
    - rewrite Hbest. repeat apply Z.max_lub.
      + exact (proj2 H1).
      + exact (proj2 H2).
      + exact (proj2 H3).
      + exact (proj2 H4). }
  assert (Hnew : TwoPathMaximum n g first (step-first) second (step-second)
      (best + Znth ((first-1)*n+(step-first)-1) g 0 +
       (if Z.eq_dec first second then 0
        else Znth ((second-1)*n+(step-second)-1) g 0))).
  { apply (four_predecessor_recurrence__synchronized_transitions
      n g first (step-first) second (step-second) f best);
      try lia.
    - intros a b c d HC. exact (proj1 (proj1 (Hpred a b c d HC))).
    - exact Hmax.
    - rewrite Hbest.
      match goal with |- context [Z.max (Z.max (Z.max ?v1 ?v2) ?v3) ?v4] =>
        destruct (Z.max_dec (Z.max (Z.max v1 v2) v3) v4) as [E|E]; rewrite E;
        [destruct (Z.max_dec (Z.max v1 v2) v3) as [E'|E']; rewrite E';
         [destruct (Z.max_dec v1 v2) as [E''|E'']; rewrite E''|] |]
      end.
      + exists (first-1), (step-first), (second-1), (step-second). split; [exact HC1|reflexivity].
      + exists (first-1), (step-first), second, (step-second-1). split; [exact HC2|reflexivity].
      + exists first, (step-first-1), (second-1), (step-second). split; [exact HC3|reflexivity].
      + exists first, (step-first-1), second, (step-second-1). split; [exact HC4|reflexivity].
    - intros a b c d HC. exact (proj1 (proj2 (Hpred a b c d HC))).
    - intros a b c d HC. exact (proj2 (proj2 (Hpred a b c d HC))). }
  intros rank a b Hrank Ha Hca Hb Hcb Hcursor.
  cbn zeta.
  destruct (Z.eq_dec rank step) as [->|Hrank_ne].
  - rewrite Znth_replace_Znth_Same by lia.
    destruct (Z.eq_dec a first) as [->|Ha_ne].
    + rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec b second) as [->|Hb_ne].
      * rewrite Znth_replace_Znth_Same by lia.
        split; [destruct (Z.eq_dec first second); lia | exact Hnew].
      * rewrite Znth_replace_Znth_Diff by lia.
        apply Hprogress; try assumption; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply Hprogress; try assumption; lia.
  - rewrite Znth_replace_Znth_Diff by lia.
    apply Hprogress; try assumption; lia.
Qed.
Lemma previous_nonnegative__candidate_second n g table step first second rank a b :
  GridDiagonalProgress n g table step first second ->
  1 <= rank -> rank < step -> rank <= 2*n ->
  a <= n -> rank-a <= n -> b <= n -> rank-b <= n ->
  0 <= GridPreviousValue table rank a b.
Proof.
  intros Hprogress Hr Hstep Hupper Ha Hac Hb Hbc.
  unfold GridPreviousValue.
  destruct (0 <? a) eqn:Ea, (a <? rank) eqn:Eac,
    (0 <? b) eqn:Eb, (b <? rank) eqn:Ebc; simpl; try lia.
  apply Z.ltb_lt in Ea, Eac, Eb, Ebc.
  specialize (Hprogress rank a b ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(lia)).
  simpl in Hprogress. lia.
Qed.
Lemma previous_skipped__candidate_second table rank a b :
  a <= 0 \/ rank <= b -> GridPreviousValue table rank a b = 0.
Proof.
  intros [Ha | Hb]; unfold GridPreviousValue.
  - rewrite (proj2 (Z.ltb_ge 0 a) Ha). reflexivity.
  - rewrite (proj2 (Z.ltb_ge b rank) Hb). destruct (0 <? a), (a <? rank), (0 <? b); reflexivity.
Qed.
Lemma grid_previous_read__candidate_third table rank a b :
  0 < a < rank -> 0 < b < rank ->
  GridPreviousValue table rank a b = Znth b (Znth a (Znth rank table nil) nil) 0.
Proof.
  intros [Ha Har] [Hb Hbr]. unfold GridPreviousValue.
  rewrite (proj2 (Z.ltb_lt 0 a) Ha), (proj2 (Z.ltb_lt a rank) Har),
    (proj2 (Z.ltb_lt 0 b) Hb), (proj2 (Z.ltb_lt b rank) Hbr).
  reflexivity.
Qed.
Lemma grid_first_previous_nonnegative__candidate_third n g table step first second :
  GridDiagonalProgress n g table step first second ->
  2 <= step <= 2*n ->
  1 <= first <= n -> 1 <= second <= n ->
  1 <= step-first <= n -> 1 <= step-second <= n ->
  0 <= GridPreviousValue table (step-1) (first-1) (second-1).
Proof.
  intros Hprog Hstep Hfirst Hsecond Hfc Hsc.
  destruct (Z_le_gt_dec first 1) as [Hfirst0 | Hfirst1].
  { unfold GridPreviousValue.
    rewrite (proj2 (Z.ltb_ge 0 (first-1))) by lia. cbn [andb]. lia. }
  destruct (Z_le_gt_dec second 1) as [Hsecond0 | Hsecond1].
  { unfold GridPreviousValue.
    rewrite (proj2 (Z.ltb_ge 0 (second-1))) by lia.
    destruct (0 <? first-1), (first-1 <? step-1); cbn [andb]; lia. }
  rewrite grid_previous_read__candidate_third by lia.
  specialize (Hprog (step-1) (first-1) (second-1)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia)).
  cbn zeta in Hprog. exact (proj1 (proj1 Hprog)).
Qed.
Lemma grid_third_observed_le__candidate_third
    (table : list (list (list Z))) (dplane : list (list Z)) (drow : list Z)
    rank a b best :
  0 < rank -> 0 < a < rank -> 0 < b < rank -> 0 <= best ->
  Znth b (Znth a (Znth rank table dplane) drow) 0 <= best ->
  GridPreviousValue table rank a b <= best.
Proof.
  intros Hrank Ha Hb Hbest Hobs.
  rewrite grid_previous_read__candidate_third by assumption.
  destruct (Z_lt_ge_dec rank (Zlength table)) as [Hin | Hout].
  - rewrite (Znth_indep table rank dplane nil) in Hobs by lia.
    destruct (Z_lt_ge_dec a (Zlength (Znth rank table nil))) as [Hrow | Hrow].
    + rewrite (Znth_indep (Znth rank table nil) a drow nil) in Hobs by lia.
      exact Hobs.
    + assert (Hnil : Znth a (Znth rank table nil) nil = nil).
      { unfold Znth at 1. apply nth_overflow. rewrite Zlength_correct in Hrow. lia. }
      rewrite Hnil. unfold Znth. destruct (Z.to_nat b); exact Hbest.
  - assert (Hnil : Znth rank table nil = nil).
    { unfold Znth. apply nth_overflow. rewrite Zlength_correct in Hout. lia. }
    rewrite Hnil. unfold Znth. destruct (Z.to_nat a), (Z.to_nat b); exact Hbest.
Qed.
Lemma fourth_nonnegative__candidate_fourth n g table step first second a b :
  GridDiagonalProgress n g table step first second ->
  2 <= step <= 2*n -> 0 <= a <= n -> 0 <= step-1-a <= n ->
  0 <= b <= n -> 0 <= step-1-b <= n ->
  0 <= GridPreviousValue table (step-1) a b.
Proof.
  intros H Hstep Ha Hac Hb Hbc.
  unfold GridPreviousValue.
  destruct (andb _ _) eqn:E; [|lia].
  apply Bool.andb_true_iff in E as [Ea Eb].
  apply Bool.andb_true_iff in Ea as [Ea Eac].
  apply Bool.andb_true_iff in Eb as [Eb Ebc].
  apply Z.ltb_lt in Ea, Eac, Eb, Ebc.
  pose proof (H (step-1) a b ltac:(lia) ltac:(lia) ltac:(lia)
    ltac:(lia) ltac:(lia) ltac:(left; lia)) as Hr.
  cbn zeta in Hr. lia.
Qed.
Lemma fourth_default_bound__candidate_fourth
    (table : list (list (list Z))) rank a b
    (plane_default : list (list Z)) (row_default : list Z) best :
  0 <= rank -> 0 <= a -> 0 <= b -> 0 <= best ->
  Znth b (Znth a (Znth rank table plane_default) row_default) 0 <= best ->
  Znth b (Znth a (Znth rank table []) []) 0 <= best.
Proof.
  intros Hr Ha Hb Hbest Hread.
  destruct (Z_lt_ge_dec rank (Zlength table)) as [Hrank|Hrank].
  - rewrite (Znth_indep table rank plane_default []) in Hread by lia.
    destruct (Z_lt_ge_dec a (Zlength (Znth rank table []))) as [Hrow|Hrow].
    + rewrite (Znth_indep (Znth rank table []) a row_default []) in Hread by lia.
      exact Hread.
    + assert (E : Znth a (Znth rank table []) [] = []).
      { unfold Znth at 1; apply nth_overflow. pose proof (Zlength_correct (Znth rank table [])) as HL.
        apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite <- HL. lia. }
      rewrite E. unfold Znth. destruct (Z.to_nat b); simpl; lia.
  - assert (E : Znth rank table [] = []).
    { unfold Znth at 1; apply nth_overflow.
      pose proof (Zlength_correct table) as HL.
      apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. rewrite <- HL. lia. }
    rewrite E. unfold Znth. destruct (Z.to_nat a), (Z.to_nat b); simpl; lia.
Qed.
Lemma grid_predecessor_interval__overflow n g table step first second a b :
  2 <= step <= 2*n ->
  a <= n -> b <= n -> step-1-a <= n -> step-1-b <= n ->
  GridDiagonalProgress n g table step first second ->
  0 <= GridPreviousValue table (step-1) a b <= 60*(step-2).
Proof.
  intros Hstep Ha Hb Hca Hcb Hprogress.
  unfold GridPreviousValue.
  destruct (andb (andb (Z.ltb 0 a) (Z.ltb a (step-1)))
                 (andb (Z.ltb 0 b) (Z.ltb b (step-1)))) eqn:Hvalid.
  - repeat rewrite Bool.andb_true_iff in Hvalid.
    destruct Hvalid as [[Ha0 Ha1] [Hb0 Hb1]].
    apply Z.ltb_lt in Ha0, Ha1, Hb0, Hb1.
    assert (Hrange : 2 <= step-1 <= 2*n) by lia.
    replace (step-2) with (step-1-1) by lia.
    exact (proj1 (Hprogress (step-1) a b Hrange
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left; lia))).
  - lia.
Qed.
