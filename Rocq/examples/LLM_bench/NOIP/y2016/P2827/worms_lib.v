From Stdlib Require Import ZArith List Permutation.
From AUXLib Require Export ListLib MonotonicList.
From MaxMinLib Require Import MaxMin.
From SumLib Require Import Sum ZRange.
Import ListNotations.
Local Open Scope Z_scope.

(** Original one-second rule; the two children receive no growth. *)
Definition WormStep (q u v:Z) (before:list Z) (x:Z) (after:list Z) : Prop :=
  max_value_of_subset Z.le (fun z => In z before) (fun z=>z) x /\
  exists rest, Permutation before (x::rest) /\
    Permutation after (map (fun z => z+q) rest ++ [x*u/v; x-x*u/v]).
Definition WormRun (input:list Z) (q u v:Z) (cuts remaining:list Z) : Prop :=
  exists states:list (list Z), Zlength states=Zlength cuts+1 /\
    Permutation input (Znth 0 states []) /\
    Permutation (Znth (Zlength cuts) states []) remaining /\
    (forall t, 0<=t<Zlength cuts ->
      WormStep q u v (Znth t states []) (Znth t cuts 0) (Znth (t+1) states [])).
Definition WormResult (input:list Z) (q u v:Z) (cuts final:list Z) : Prop :=
  WormRun input q u v cuts final /\ decreasing final.
Definition WormRemaining (initial left right:list Z) (h0 h1 h2 growth:Z) : list Z :=
  map (fun z=>z+growth)
    (sublist h0 (Zlength initial) initial ++
     sublist h1 (Zlength left) left ++ sublist h2 (Zlength right) right).
Definition WormHistogram (input frequency:list Z) (lo hi:Z) : Prop :=
  forall x, 0<=x<Zlength frequency ->
    Znth x frequency 0 = Sum.sum (fun t => lo<=t<hi)
      (fun t => if Z.eq_dec (Znth t input 0) x then 1 else 0).
Definition WormSortRemaining (original current frequency:list Z) (i value:Z) : Prop :=
  exists rest, Permutation original (sublist 0 i current ++ rest) /\
    decreasing (sublist 0 i current) /\
    Forall (fun x=>value<=x) (sublist 0 i current) /\
    Forall (fun x=>0<=x<=value) rest /\
    WormHistogram rest frequency 0 (Zlength rest) /\
    i+Zlength rest=Zlength original.
Definition WormBirthKeys (cuts left right:list Z) (q u v:Z) : Prop :=
  forall t, 0<=t<Zlength cuts ->
    Znth t left 0=Znth t cuts 0*u/v-(t+1)*q /\
    Znth t right 0=Znth t cuts 0-Znth t cuts 0*u/v-(t+1)*q.

(** Precise observations supplied to the scalar maximum selector. *)
Definition WormCandidates (initial left right:list Z) (h0 h1 h2 a b c:Z) : Prop :=
 ((h0<Zlength initial /\ a=Znth h0 initial 0) \/ (h0=Zlength initial /\ a= -2000000000)) /\
 ((h1<Zlength left /\ b=Znth h1 left 0) \/ (h1=Zlength left /\ b= -2000000000)) /\
 ((h2<Zlength right /\ c=Znth h2 right 0) \/ (h2=Zlength right /\ c= -2000000000)).

From Stdlib Require Import Lia.
From Stdlib Require Import micromega.Lia.
Lemma worm_split_bounds__cut_transition : forall x u v,
  0<=x -> 0<u<v -> 0<=x*u/v<=x.
Proof.
  intros x u v Hx [Hu Hv]. split.
  - apply Z.div_pos; nia.
  - apply Z.div_le_upper_bound; nia.
Qed.
Lemma worm_suffix_bound__cut_transition : forall l h a,
  decreasing l -> 0<=h<=Zlength l ->
  (h<Zlength l -> Znth h l 0<=a) ->
  Forall (fun z=>z<=a) (sublist h (Zlength l) l).
Proof.
  intros l h a Hdec Hh Ha.
  apply (proj2 (Forall_Znth (fun z=>z<=a) 0 _)).
  intros i Hi. rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia.
  apply (proj2 (mono_noninc_iff_decreasing l)) in Hdec.
  specialize (Hdec h (i+h) ltac:(lia) ltac:(lia) ltac:(lia)).
  specialize (Ha ltac:(lia)). lia.
Qed.
Lemma worm_selected_max__cut_transition : forall xs ls rs h0 h1 h2 a b c,
  decreasing xs -> decreasing ls -> decreasing rs ->
  0<=h0<=Zlength xs -> 0<=h1<=Zlength ls -> 0<=h2<=Zlength rs ->
  h0+h1+h2<Zlength xs+Zlength ls+Zlength rs ->
  (forall t,0<=t<Zlength xs -> -2000000000<Znth t xs 0) ->
  (forall t,0<=t<Zlength ls -> -2000000000<Znth t ls 0) ->
  (forall t,0<=t<Zlength rs -> -2000000000<Znth t rs 0) ->
  WormCandidates xs ls rs h0 h1 h2 a b c -> b<=a -> c<=a ->
  h0<Zlength xs /\ a=Znth h0 xs 0 /\
  Forall (fun z=>z<=a)
    (sublist h0 (Zlength xs) xs ++ sublist h1 (Zlength ls) ls ++ sublist h2 (Zlength rs) rs).
Proof.
  intros xs ls rs h0 h1 h2 a b c Hxs Hls Hrs H0 H1 H2 Hnon B0 B1 B2
    [Ca [Cb Cc]] Hba Hca.
  assert (Hactive:h0<Zlength xs /\ a=Znth h0 xs 0).
  { destruct Ca as [Ca|[C0 Ca]]; [exact Ca|].
    destruct Cb as [[C1 Cb]|[C1 Cb]]; destruct Cc as [[C2 Cc]|[C2 Cc]].
    - pose proof (B1 h1 ltac:(lia)); lia.
    - pose proof (B1 h1 ltac:(lia)); lia.
    - pose proof (B2 h2 ltac:(lia)); lia.
    - lia. }
  destruct Hactive as [Hlive Ha]. split; [exact Hlive|]. split; [exact Ha|].
  rewrite !Forall_app. split.
  - apply worm_suffix_bound__cut_transition; auto. intros; lia.
  - split.
    + apply worm_suffix_bound__cut_transition; auto. intros H.
      destruct Cb as [[? ?]|[? ?]]; lia.
    + apply worm_suffix_bound__cut_transition; auto. intros H.
      destruct Cc as [[? ?]|[? ?]]; lia.
Qed.
Lemma worm_split_mono__cut_transition : forall x y u v,
  0<=x<=y -> 0<u<v ->
  x*u/v<=y*u/v /\ x-x*u/v<=y-y*u/v.
Proof.
  intros x y u v [Hx Hxy] [Hu Hv].
  assert (H1:x*u/v<=y*u/v).
  { apply Z.div_le_mono; nia. }
  split; [exact H1|].
  assert (Hd:y*u/v<=x*u/v+(y-x)).
  { rewrite <- Z.div_add by lia. apply Z.div_le_mono; nia. }
  lia.
Qed.
Lemma worm_split_lipschitz__cut_transition : forall x y q u v,
  0<=x -> 0<=y -> 0<=q -> 0<u<v -> x<=y+q ->
  x*u/v<=y*u/v+q /\ x-x*u/v<=y-y*u/v+q.
Proof.
  intros x y q u v Hx Hy Hq Huv Hxy.
  destruct (worm_split_mono__cut_transition x (y+q) u v ltac:(lia) Huv) as [H1 H2].
  assert (Hd:(y+q)*u/v<=y*u/v+q).
  { rewrite <- Z.div_add by lia. apply Z.div_le_mono; nia. }
  assert (He:y*u/v<=(y+q)*u/v).
  { apply Z.div_le_mono; nia. }
  lia.
Qed.
Lemma worm_run_permutation__cut_transition : forall input input' q u v cuts rem rem',
  Permutation input' input -> Permutation rem rem' ->
  WormRun input q u v cuts rem -> WormRun input' q u v cuts rem'.
Proof.
  intros input input' q u v cuts rem rem' Hi Hr [st [Hlen [H0 [He Hsteps]]]].
  exists st. split; [exact Hlen|].
  split; [eapply Permutation_trans; eauto|].
  split; [eapply Permutation_trans; eauto|exact Hsteps].
Qed.
Lemma worm_step_permutation__cut_transition : forall q u v a a' x b b',
  Permutation a' a -> Permutation b b' -> WormStep q u v a x b ->
  WormStep q u v a' x b'.
Proof.
  intros q u v a a' x b b' Ha Hb [Hmax [rest [Hrest Hout]]].
  split.
  - destruct Hmax as [w [[Hin Hle] Heq]]. exists w. split; [split|exact Heq].
    + eapply Permutation_in; [apply Permutation_sym; exact Ha|exact Hin].
    + intros z Hz. apply Hle. eapply Permutation_in; [exact Ha|exact Hz].
  - exists rest. split.
    + eapply Permutation_trans; eauto.
    + eapply Permutation_trans; [apply Permutation_sym; exact Hb|exact Hout].
Qed.
Lemma worm_run_snoc__cut_transition : forall input q u v cuts rem x rem',
  WormRun input q u v cuts rem -> WormStep q u v rem x rem' ->
  WormRun input q u v (cuts++[x]) rem'.
Proof.
  intros input q u v cuts rem x rem' [st [Hl [Hi [Hr Hs]]]] Hstep.
  pose proof (Zlength_nonneg cuts) as Hc.
  exists (st++[rem']). rewrite Zlength_app_cons, Zlength_app_cons.
  split; [lia|]. split.
  - rewrite app_Znth1 by lia. exact Hi.
  - split.
    + rewrite app_Znth2 by lia. replace (Zlength cuts+1-Zlength st) with 0 by lia.
      simpl. apply Permutation_refl.
    + intros t Ht. destruct (Z_lt_ge_dec t (Zlength cuts)) as [Htold|Htnew].
      * rewrite (app_Znth1 0 cuts [x] t) by lia.
        rewrite (app_Znth1 [] st [rem'] t) by lia.
        rewrite (app_Znth1 [] st [rem'] (t+1)) by lia.
        apply Hs; lia.
      * assert (t=Zlength cuts) by lia. subst t.
        rewrite (app_Znth2 0 cuts [x] (Zlength cuts)) by lia.
        rewrite (app_Znth1 [] st [rem'] (Zlength cuts)) by lia.
        rewrite (app_Znth2 [] st [rem'] (Zlength cuts+1)) by lia.
        replace (Zlength cuts-Zlength cuts) with 0 by lia.
        replace (Zlength cuts+1-Zlength st) with 0 by lia.
        simpl. eapply worm_step_permutation__cut_transition.
        -- exact Hr.
        -- apply Permutation_refl.
        -- exact Hstep.
Qed.
Lemma worm_Znth_snoc__cut_transition : forall {A:Type} (l:list A) x d i,
  0<=i<=Zlength l ->
  Znth i (l++[x]) d = if Z.eq_dec i (Zlength l) then x else Znth i l d.
Proof.
  intros A l x d i Hi. destruct (Z.eq_dec i (Zlength l)) as [He|Hne].
  - subst i. rewrite app_Znth2 by lia. replace (Zlength l-Zlength l) with 0 by lia.
    reflexivity.
  - rewrite app_Znth1 by lia. reflexivity.
Qed.
Lemma worm_birth_append__cut_transition : forall cs ls rs s g q u v x,
  Zlength cs=s -> Zlength ls=s -> Zlength rs=s -> g=s*q ->
  WormBirthKeys cs ls rs q u v ->
  WormBirthKeys (cs++[x]) (ls++[x*u/v-(g+q)])
    (rs++[x-x*u/v-(g+q)]) q u v.
Proof.
  intros cs ls rs s g q u v x Hc Hl Hr Hg Hb t Ht.
  rewrite Zlength_app_cons in Ht.
  rewrite !worm_Znth_snoc__cut_transition by lia.
  rewrite Hc, Hl, Hr.
  destruct (Z.eq_dec t s) as [He|Hne].
  - subst t. split; nia.
  - apply Hb. lia.
Qed.
Lemma worm_decreasing_snoc__cut_transition : forall l y,
  decreasing l -> (0<Zlength l -> y<=Znth (Zlength l-1) l 0) ->
  decreasing (l++[y]).
Proof.
  intros l y Hd Hy. apply (proj1 (mono_noninc_iff_decreasing _)).
  apply (proj2 (mono_noninc_iff_decreasing l)) in Hd.
  intros i j Hi Hij Hj. rewrite Zlength_app_cons in Hj.
  rewrite !worm_Znth_snoc__cut_transition by lia.
  destruct (Z.eq_dec i (Zlength l)); destruct (Z.eq_dec j (Zlength l)); try lia.
  - specialize (Hy ltac:(lia)).
    specialize (Hd i (Zlength l-1) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - apply Hd; lia.
Qed.
Lemma worm_birth_decreasing__cut_transition : forall cs ls rs s g q u v x,
  Zlength cs=s -> Zlength ls=s -> Zlength rs=s -> g=s*q ->
  0<=s -> 0<=q -> 0<u<v -> 0<=x ->
  (forall t,0<=t<s -> 0<=Znth t cs 0) ->
  (s=0 \/ x<=Znth (s-1) cs 0+q) ->
  decreasing ls -> decreasing rs -> WormBirthKeys cs ls rs q u v ->
  decreasing (ls++[x*u/v-(g+q)]) /\
  decreasing (rs++[x-x*u/v-(g+q)]).
Proof.
  intros cs ls rs s g q u v x Hc Hl Hr Hg Hs Hq Huv Hx Hcuts Hprev Hls Hrs Hb.
  assert (Hlast: 0<s ->
    x*u/v-(g+q)<=Znth (s-1) ls 0 /\
    x-x*u/v-(g+q)<=Znth (s-1) rs 0).
  { intros Hpos. destruct Hprev as [Hnone|Hprev]; [lia|].
    specialize (Hcuts (s-1) ltac:(lia)).
    destruct (worm_split_lipschitz__cut_transition x (Znth (s-1) cs 0) q u v
      Hx Hcuts Hq Huv Hprev) as [Hleft Hright].
    specialize (Hb (s-1) ltac:(lia)). destruct Hb as [Hb1 Hb2].
    split; nia. }
  split; apply worm_decreasing_snoc__cut_transition; auto;
    intros Hpos; rewrite ?Hl, ?Hr in *; specialize (Hlast ltac:(lia)); lia.
Qed.
Lemma worm_suffix_pop__cut_transition : forall l h,
  0<=h<Zlength l ->
  sublist h (Zlength l) l = Znth h l 0::sublist (h+1) (Zlength l) l.
Proof.
  intros l h Hh. rewrite (sublist_split h (Zlength l) (h+1)) by lia.
  rewrite (sublist_single 0 h l) by lia. reflexivity.
Qed.
Lemma worm_suffix_snoc__cut_transition : forall (l:list Z) (h x:Z),
  0<=h<=Zlength l ->
  sublist h (Zlength (l++[x])) (l++[x]) = sublist h (Zlength l) l++[x].
Proof.
  intros l h x Hh. rewrite Zlength_app_cons.
  rewrite (sublist_split h (Zlength l+1) (Zlength l)) by
    (rewrite ?Zlength_app_cons; lia).
  rewrite sublist_split_app_l by lia.
  rewrite (sublist_split_app_r (Zlength l) (Zlength l+1) (Zlength l)) by lia.
  replace (Zlength l-Zlength l) with 0 by lia.
  replace (Zlength l+1-Zlength l) with 1 by lia.
  reflexivity.
Qed.
Lemma worm_append_perm__cut_transition : forall (a b c:list Z) (x y:Z),
  Permutation (a++(b++[x])++(c++[y])) ((a++b++c)++[x;y]).
Proof.
  intros. rewrite <-!app_assoc. apply Permutation_app_head.
  apply Permutation_app_head. simpl. apply Permutation_middle.
Qed.
Lemma worm_cut_refinement__cut_transition : forall K P N k g q u v,
  Permutation K (k::P) ->
  Forall (fun z=>0<=z+g) K -> Forall (fun z=>z<=k) K ->
  Forall (fun z=>z<=100000000) K ->
  0<=q -> 0<u<v -> 0<=g -> g+q<=1400000000 ->
  Permutation N (map (fun z=>z+(g+q))
    (P++[ (k+g)*u/v-(g+q); (k+g)-(k+g)*u/v-(g+q)])) ->
  WormStep q u v (map (fun z=>z+g) K) (k+g) N /\
  Forall (fun z=>0<=z<=1500000000) N /\
  Forall (fun z=>z<=k+g+q) N.
Proof.
  intros K P N k g q u v Hp Hnon Hmax Hupper Hq Huv Hg Hgg HN.
  assert (Hbounds: 0<=k+g /\ k<=100000000).
  { apply (Permutation_Forall Hp) in Hnon.
    apply (Permutation_Forall Hp) in Hupper.
    inversion Hnon; inversion Hupper; subst; auto. }
  assert (Hpn:Forall (fun z=>0<=z+g) P).
  { apply (Permutation_Forall Hp) in Hnon. inversion Hnon; auto. }
  assert (Hpm:Forall (fun z=>z<=k) P).
  { apply (Permutation_Forall Hp) in Hmax. inversion Hmax; auto. }
  assert (Hpu:Forall (fun z=>z<=100000000) P).
  { apply (Permutation_Forall Hp) in Hupper. inversion Hupper; auto. }
  destruct (worm_split_bounds__cut_transition (k+g) u v ltac:(lia) Huv) as [Hd0 Hdx].
  assert (Hout:Permutation N
    (map (fun z=>z+q) (map (fun z=>z+g) P)++[(k+g)*u/v;k+g-(k+g)*u/v])).
  { eapply Permutation_trans; [exact HN|].
    rewrite map_app, map_map. simpl.
    replace ((k+g)*u/v-(g+q)+(g+q)) with ((k+g)*u/v) by lia.
    replace (k+g-(k+g)*u/v-(g+q)+(g+q)) with (k+g-(k+g)*u/v) by lia.
    apply Permutation_app_tail.
    replace (map (fun z:Z=>z+g+q) P) with (map (fun z:Z=>z+(g+q)) P)
      by (apply map_ext; intros; lia).
    apply Permutation_refl. }
  split.
  - split.
    + exists (k+g). split; [split|reflexivity].
      * eapply Permutation_in; [apply Permutation_sym; exact (Permutation_map (fun z:Z=>z+g) Hp)|].
        simpl. left; reflexivity.
      * intros z Hz. apply in_map_iff in Hz. destruct Hz as [a [<- Ha]].
        rewrite Forall_forall in Hmax. specialize (Hmax a Ha). lia.
    + exists (map (fun z=>z+g) P). split; [exact (Permutation_map (fun z:Z=>z+g) Hp)|exact Hout].
  - split.
    + apply (Permutation_Forall (Permutation_sym Hout)). rewrite Forall_app.
      split.
      * rewrite !Forall_map, Forall_forall. intros z Hz.
        rewrite Forall_forall in Hpn,Hpu. specialize (Hpn z Hz); specialize (Hpu z Hz). lia.
      * repeat constructor; lia.
    + apply (Permutation_Forall (Permutation_sym Hout)). rewrite Forall_app.
      split.
      * rewrite !Forall_map, Forall_forall. intros z Hz.
        rewrite Forall_forall in Hpm. specialize (Hpm z Hz). lia.
      * repeat constructor; lia.
Qed.
Lemma worm_suffix_Forall__cut_transition : forall (P:Z->Prop) l h,
  0<=h<=Zlength l ->
  (forall t,0<=t<Zlength l -> P (Znth t l 0)) ->
  Forall P (sublist h (Zlength l) l).
Proof.
  intros P l h Hh Hprop. apply (proj2 (Forall_Znth P 0 _)).
  intros i Hi. rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia. apply Hprop; lia.
Qed.
Lemma worm_pop_three__cut_transition : forall xs ls rs h0 h1 h2 j0 j1 j2 k,
  0<=h0<=Zlength xs -> 0<=h1<=Zlength ls -> 0<=h2<=Zlength rs ->
  ((h0<Zlength xs /\ k=Znth h0 xs 0 /\ j0=h0+1 /\ j1=h1 /\ j2=h2) \/
   (h1<Zlength ls /\ k=Znth h1 ls 0 /\ j0=h0 /\ j1=h1+1 /\ j2=h2) \/
   (h2<Zlength rs /\ k=Znth h2 rs 0 /\ j0=h0 /\ j1=h1 /\ j2=h2+1)) ->
  Permutation
    (sublist h0 (Zlength xs) xs++sublist h1 (Zlength ls) ls++sublist h2 (Zlength rs) rs)
    (k::(sublist j0 (Zlength xs) xs++sublist j1 (Zlength ls) ls++sublist j2 (Zlength rs) rs)) /\
  0<=j0<=Zlength xs /\ 0<=j1<=Zlength ls /\ 0<=j2<=Zlength rs.
Proof.
  intros xs ls rs h0 h1 h2 j0 j1 j2 k H0 H1 H2 Hcase.
  destruct Hcase as [[Hlive [Hkey [? [? ?]]]]|[[Hlive [Hkey [? [? ?]]]]|[Hlive [Hkey [? [? ?]]]]]];
    subst j0 j1 j2 k; split; try lia.
  - rewrite (worm_suffix_pop__cut_transition xs h0) by lia. simpl. apply Permutation_refl.
  - rewrite (worm_suffix_pop__cut_transition ls h1) by lia.
    apply Permutation_sym, Permutation_middle.
  - rewrite (worm_suffix_pop__cut_transition rs h2) by lia.
    rewrite !app_assoc. apply Permutation_sym, Permutation_middle.
Qed.
Lemma worm_remaining_append__cut_transition : forall xs ls rs j0 j1 j2 g l r,
  0<=j1<=Zlength ls -> 0<=j2<=Zlength rs ->
  Permutation (WormRemaining xs (ls++[l]) (rs++[r]) j0 j1 j2 g)
    (map (fun z=>z+g)
      ((sublist j0 (Zlength xs) xs++sublist j1 (Zlength ls) ls++sublist j2 (Zlength rs) rs)++[l;r])).
Proof.
  intros. unfold WormRemaining. rewrite !worm_suffix_snoc__cut_transition by lia.
  apply Permutation_map, worm_append_perm__cut_transition.
Qed.
Lemma worm_advance__cut_transition : forall xs ls rs cs s g q u v h0 h1 h2 j0 j1 j2 k,
  Zlength cs=s -> Zlength ls=s -> Zlength rs=s -> g=s*q ->
  0<=s -> 0<=q -> 0<u<v -> 0<=g -> g+q<=1400000000 ->
  0<=h0<=Zlength xs -> 0<=h1<=s -> 0<=h2<=s ->
  0<=j0<=Zlength xs -> 0<=j1<=s -> 0<=j2<=s ->
  (forall t,0<=t<Zlength xs -> Znth t xs 0<=100000000) ->
  (forall t,0<=t<s -> (-1400000000<=Znth t ls 0<=100000000) /\
    -1400000000<=Znth t rs 0<=100000000) ->
  (forall z, In z (WormRemaining xs ls rs h0 h1 h2 g) -> 0<=z<=1500000000) ->
  Forall (fun z=>z<=k)
    (sublist h0 (Zlength xs) xs++sublist h1 (Zlength ls) ls++sublist h2 (Zlength rs) rs) ->
  Permutation
    (sublist h0 (Zlength xs) xs++sublist h1 (Zlength ls) ls++sublist h2 (Zlength rs) rs)
    (k::(sublist j0 (Zlength xs) xs++sublist j1 (Zlength ls) ls++sublist j2 (Zlength rs) rs)) ->
  (s=0 \/ forall z,In z (WormRemaining xs ls rs h0 h1 h2 g) -> z<=Znth (s-1) cs 0+q) ->
  decreasing ls -> decreasing rs -> WormBirthKeys cs ls rs q u v ->
  WormRun xs q u v cs (WormRemaining xs ls rs h0 h1 h2 g) ->
  (forall t,0<=t<s -> 0<=Znth t cs 0<=1500000000) ->
  let x:=k+g in let l:=x*u/v-(g+q) in let r:=x-x*u/v-(g+q) in
  decreasing (ls++[l]) /\ decreasing (rs++[r]) /\
  (forall t,0<=t<s+1 -> (-1400000000<=Znth t (ls++[l]) 0<=100000000) /\
    -1400000000<=Znth t (rs++[r]) 0<=100000000) /\
  (forall z,In z (WormRemaining xs (ls++[l]) (rs++[r]) j0 j1 j2 (g+q)) -> 0<=z<=1500000000) /\
  WormBirthKeys (cs++[x]) (ls++[l]) (rs++[r]) q u v /\
  WormRun xs q u v (cs++[x]) (WormRemaining xs (ls++[l]) (rs++[r]) j0 j1 j2 (g+q)) /\
  (forall t,0<=t<s+1 -> 0<=Znth t (cs++[x]) 0<=1500000000) /\
  (forall z,In z (WormRemaining xs (ls++[l]) (rs++[r]) j0 j1 j2 (g+q)) -> z<=Znth s (cs++[x]) 0+q) /\
  0<=x<=1500000000 /\ k<=100000000.
Proof.
  intros xs ls rs cs s g q u v h0 h1 h2 j0 j1 j2 k Hc Hl Hr Hg Hs Hq Huv Hgn Hgg
    H0 H1 H2 J0 J1 J2 Bx Blr Brange Hmax Hp Hprev Hdl Hdr Hb Hrun Bcuts.
  cbv zeta.
  set (K:=sublist h0 (Zlength xs) xs++sublist h1 (Zlength ls) ls++sublist h2 (Zlength rs) rs) in *.
  set (P:=sublist j0 (Zlength xs) xs++sublist j1 (Zlength ls) ls++sublist j2 (Zlength rs) rs) in *.
  assert (Hnon:Forall (fun z:Z=>0<=z+g) K).
  { rewrite Forall_forall. intros z Hz. specialize (Brange (z+g)). apply Brange.
    unfold WormRemaining. fold K. exact (in_map (fun z:Z=>z+g) K z Hz). }
  assert (Hup:Forall (fun z:Z=>z<=100000000) K).
  { unfold K. rewrite !Forall_app. split.
    - apply worm_suffix_Forall__cut_transition; auto.
    - split; apply worm_suffix_Forall__cut_transition; try lia;
      intros t Ht; specialize (Blr t ltac:(lia)); lia. }
  assert (Hxin:In (k+g) (WormRemaining xs ls rs h0 h1 h2 g)).
  { unfold WormRemaining. fold K. eapply Permutation_in;
      [apply Permutation_sym; exact (Permutation_map (fun z:Z=>z+g) Hp)|]. simpl; auto. }
  pose proof (Brange (k+g) Hxin) as Hxb.
  assert (Hkb:k<=100000000).
  { apply (Permutation_Forall Hp) in Hup. inversion Hup; auto. }
  assert (Hpv:s=0 \/ k+g<=Znth (s-1) cs 0+q).
  { destruct Hprev; [auto|right; auto]. }
  destruct (worm_birth_decreasing__cut_transition cs ls rs s g q u v (k+g)
    Hc Hl Hr Hg Hs Hq Huv ltac:(lia) ltac:(intros t Ht; specialize (Bcuts t Ht);lia)
    Hpv Hdl Hdr Hb) as [Hnl Hnr].
  pose proof (worm_remaining_append__cut_transition xs ls rs j0 j1 j2 (g+q)
    ((k+g)*u/v-(g+q)) (k+g-(k+g)*u/v-(g+q)) ltac:(lia) ltac:(lia)) as HN.
  fold P in HN.
  destruct (worm_cut_refinement__cut_transition K P _ k g q u v Hp Hnon Hmax Hup Hq Huv Hgn Hgg HN)
    as [Hstep [Hnext Hnextmax]].
  destruct (worm_split_bounds__cut_transition (k+g) u v ltac:(lia) Huv) as [Hd0 Hdx].
  split; [exact Hnl|]. split; [exact Hnr|]. split.
  - intros t Ht. rewrite !worm_Znth_snoc__cut_transition by lia. rewrite Hl,Hr.
    destruct (Z.eq_dec t s); [subst; split; lia|apply Blr; lia].
  - split.
    + rewrite Forall_forall in Hnext. exact Hnext.
    + split.
      * eapply worm_birth_append__cut_transition; eauto.
      * split.
        -- eapply worm_run_snoc__cut_transition; eauto.
        -- split.
           ++ intros t Ht. rewrite worm_Znth_snoc__cut_transition by lia. rewrite Hc.
              destruct (Z.eq_dec t s); [exact Hxb|apply Bcuts; lia].
           ++ split.
              ** rewrite (worm_Znth_snoc__cut_transition cs (k+g) 0 s) by lia.
                 rewrite Hc. destruct (Z.eq_dec s s); [|contradiction].
                 rewrite Forall_forall in Hnextmax. exact Hnextmax.
              ** split; assumption.
Qed.
Lemma worm_histogram_occurrence__sort_consumption : forall l x,
  Sum.sum (fun t => 0<=t<Zlength l)
    (fun t => if Z.eq_dec (Znth t l 0) x then 1 else 0) =
  Z.of_nat (count_occ Z.eq_dec l x).
Proof.
  intros l x. rewrite <- (list_sum_map_as_Z_range_sum 0
    (fun z => if Z.eq_dec z x then 1 else 0) l).
  induction l as [|a l IH]; [reflexivity|].
  change ((if Z.eq_dec a x then 1 else 0) +
    ListLib.sum (map (fun z => if Z.eq_dec z x then 1 else 0) l) =
    Z.of_nat (if Z.eq_dec a x then S (count_occ Z.eq_dec l x)
      else count_occ Z.eq_dec l x)).
  destruct (Z.eq_dec a x); rewrite IH; [rewrite Nat2Z.inj_succ|]; lia.
Qed.
Lemma worm_histogram_remove__sort_consumption : forall rest r fs x,
  WormHistogram rest fs 0 (Zlength rest) ->
  Permutation rest (x::r) -> 0<=x<Zlength fs ->
  WormHistogram r (replace_Znth x (Znth x fs 0-1) fs) 0 (Zlength r).
Proof.
  intros rest r fs x HH HP Hx y Hy.
  assert (HL: Zlength (replace_Znth x (Znth x fs 0-1) fs)=Zlength fs).
  { apply Zlength_replace_Znth. }
  rewrite HL in Hy.
  specialize (HH y Hy). rewrite worm_histogram_occurrence__sort_consumption in HH |- *.
  pose proof (proj1 (Permutation_count_occ Z.eq_dec rest (x::r)) HP y) as HC.
  simpl in HC. destruct (Z.eq_dec x y) as [E|E].
  - subst y. rewrite Znth_replace_Znth_Same by exact Hx. rewrite HC in HH. lia.
  - rewrite Znth_replace_Znth_Diff by (try exact Hx; try exact Hy; auto).
    rewrite HC in HH. exact HH.
Qed.
Lemma worm_prefix_nat__sort_consumption : forall (l:list Z) k v,
  (k<length l)%nat -> firstn (S k) (replace_nth k l v)=firstn k l++[v].
Proof.
  induction l; intros [|k] v H; simpl in *; try lia; auto.
  rewrite IHl by lia. reflexivity.
Qed.
Lemma worm_prefix__sort_consumption : forall (l:list Z) i v,
  0<=i<Zlength l ->
  sublist 0 (i+1) (replace_Znth i v l)=sublist 0 i l++[v].
Proof.
  intros l i v Hi. unfold sublist, replace_Znth. simpl.
  replace (Z.to_nat (i+1)) with (S (Z.to_nat i)) by lia.
  apply worm_prefix_nat__sort_consumption. rewrite Zlength_correct in Hi. lia.
Qed.
Lemma worm_sort_consume__sort_consumption : forall xs ys fs i value,
  0<=i<Zlength ys -> 0<=value<Zlength fs ->
  WormSortRemaining xs ys fs i value -> Znth value fs 0>0 ->
  WormSortRemaining xs (replace_Znth i value ys)
    (replace_Znth value (Znth value fs 0-1) fs) (i+1) value.
Proof.
  intros xs ys fs i value Hi Hv [rest [HP [HD [HF [HR [HH HL]]]]]] Hpos.
  pose proof (HH value Hv) as HC.
  rewrite worm_histogram_occurrence__sort_consumption in HC.
  assert (Hin: In value rest).
  { apply (proj2 (count_occ_In Z.eq_dec rest value)). lia. }
  apply in_split in Hin as [a [b E]].
  assert (Hperm: Permutation rest (value::(a++b))).
  { rewrite E. symmetry. apply Permutation_middle. }
  exists (a++b). rewrite worm_prefix__sort_consumption by exact Hi.
  split.
  - eapply Permutation_trans; [exact HP|].
    rewrite <- app_assoc. apply Permutation_app_head. exact Hperm.
  - split.
    + apply (proj2 (decreasing_app _ _)). split; [exact HD|].
      split; [simpl; auto|]. intros z w Hz Hw. simpl in Hw.
      destruct Hw as [<-|[]]. apply Forall_forall with (x:=z) in HF; auto. lia.
    + split.
      * apply Forall_app. split; [exact HF|]. constructor; [lia|constructor].
      * split.
        -- pose proof (Permutation_Forall Hperm HR) as H.
           inversion H; assumption.
        -- split.
           ++ eapply worm_histogram_remove__sort_consumption; eauto.
           ++ pose proof (Permutation_length Hperm) as Hlen.
              rewrite !Zlength_correct in *. simpl in Hlen. lia.
Qed.
Lemma worm_sort_lower__sort_consumption : forall xs ys fs i value,
  0<=value<Zlength fs -> WormSortRemaining xs ys fs i value ->
  Znth value fs 0<=0 -> WormSortRemaining xs ys fs i (value-1).
Proof.
  intros xs ys fs i value Hv [rest [HP [HD [HF [HR [HH HL]]]]]] Hz.
  pose proof (HH value Hv) as HC.
  rewrite worm_histogram_occurrence__sort_consumption in HC.
  assert (Hnot: ~In value rest).
  { apply (proj2 (count_occ_not_In Z.eq_dec rest value)). lia. }
  exists rest. split; [exact HP|]. split; [exact HD|]. split.
  - rewrite Forall_forall in HF |- *. intros x Hx.
    specialize (HF x Hx). lia.
  - split.
    + rewrite Forall_forall in HR |- *. intros x Hx.
      specialize (HR x Hx). assert (x<>value) by (intro E; subst; contradiction). lia.
    + split; assumption.
Qed.
Lemma worm_suffix_cons__drain_transition : forall (l:list Z) h,
  0<=h<Zlength l -> sublist h (Zlength l) l = Znth h l 0 :: sublist (h+1) (Zlength l) l.
Proof.
  intros l h H. rewrite (sublist_split h (Zlength l) (h+1) l) by lia.
  rewrite (sublist_single 0 h l H). reflexivity.
Qed.
Lemma worm_suffix_max__drain_transition : forall l h a,
  decreasing l -> 0<=h<=Zlength l ->
  ((h<Zlength l /\ a=Znth h l 0) \/ (h=Zlength l /\ a= -2000000000)) ->
  forall z, In z (sublist h (Zlength l) l) -> z<=a.
Proof.
  intros l h a Hd Hh [[Hlt Ha]|[He Ha]] z Hz.
  - subst a. apply (proj2 (mono_noninc_iff_decreasing l)) in Hd.
    apply In_nth with (d:=0) in Hz. destruct Hz as [i [Hi Hz]].
    assert (Hlen: Zlength (sublist h (Zlength l) l)=Zlength l-h) by (rewrite Zlength_sublist; lia).
    assert (Hib:0<=Z.of_nat i<Zlength l-h) by (rewrite <-Hlen; rewrite Zlength_correct; lia).
    assert (Heq:Znth (Z.of_nat i) (sublist h (Zlength l) l) 0=z).
    { unfold Znth. rewrite Nat2Z.id. exact Hz. }
    rewrite Znth_sublist in Heq by lia. rewrite <-Heq. specialize (Hd h (Z.of_nat i+h) ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - subst h. rewrite Zsublist_nil in Hz by lia. contradiction.
Qed.
Lemma worm_valid_choice__drain_transition : forall (x y z:list Z) hx hy hz a b c,
  0<=hx<=Zlength x -> 0<=hy<=Zlength y -> 0<=hz<=Zlength z ->
  hx+hy+hz<Zlength x+Zlength y+Zlength z ->
  (forall i,0<=i<Zlength x -> -1400000000<=Znth i x 0) ->
  (forall i,0<=i<Zlength y -> -1400000000<=Znth i y 0) ->
  (forall i,0<=i<Zlength z -> -1400000000<=Znth i z 0) ->
  WormCandidates x y z hx hy hz a b c -> b<=a -> c<=a -> hx<Zlength x.
Proof.
  intros x y z hx hy hz a b c Hx Hy Hz Htotal Bx By Bz Hc Hb Hcc.
  unfold WormCandidates in Hc. destruct Hc as [Cx [Cy Cz]].
  destruct Cx as [[? ?]|[Ex Ea]]; [assumption|].
  destruct Cy as [[Ly Ey]|[Ey Eb]]; destruct Cz as [[Lz Ez]|[Ez Ec]];
    try specialize (By hy ltac:(lia)); try specialize (Bz hz ltac:(lia)); lia.
Qed.
Lemma worm_selected_pop__drain_transition : forall x y z hx hy hz a b c g s,
  0<=hx<=Zlength x -> 0<=hy<=Zlength y -> 0<=hz<=Zlength z ->
  decreasing x -> decreasing y -> decreasing z ->
  WormCandidates x y z hx hy hz a b c ->
  (s=0 /\ hx<Zlength x /\ b<=a /\ c<=a) \/
  (s=1 /\ hy<Zlength y /\ a<=b /\ c<=b) \/
  (s=2 /\ hz<Zlength z /\ a<=c /\ b<=c) ->
  let k:=if Z.eq_dec s 0 then a else if Z.eq_dec s 1 then b else c in
  let nx:=if Z.eq_dec s 0 then hx+1 else hx in
  let ny:=if Z.eq_dec s 1 then hy+1 else hy in
  let nz:=if Z.eq_dec s 2 then hz+1 else hz in
  Permutation (WormRemaining x y z hx hy hz g) (k+g::WormRemaining x y z nx ny nz g) /\
  (forall w, In w (WormRemaining x y z hx hy hz g) -> w<=k+g).
Proof.
  intros x y z hx hy hz a b c g s Hx Hy Hz Dx Dy Dz C Choice.
  pose proof (worm_suffix_max__drain_transition x hx a Dx Hx (proj1 C)) as Mx.
  pose proof (worm_suffix_max__drain_transition y hy b Dy Hy (proj1 (proj2 C))) as My.
  pose proof (worm_suffix_max__drain_transition z hz c Dz Hz (proj2 (proj2 C))) as Mz.
  destruct C as [Cx [Cy Cz]].
  destruct Choice as [[Es [Hv [Hab Hac]]]|[[Es [Hv [Hba Hbc]]]|[Es [Hv [Hca Hcb]]]]]; subst s; cbn.
  - assert (Ea:a=Znth hx x 0) by (destruct Cx as [[? ?]|[? ?]]; [assumption|lia]). subst a.
    split.
    + unfold WormRemaining. rewrite (worm_suffix_cons__drain_transition x hx ltac:(lia)). cbn. apply Permutation_refl.
    + intros w Hw. unfold WormRemaining in Hw. apply in_map_iff in Hw. destruct Hw as [t [<- Ht]].
      apply in_app_iff in Ht. destruct Ht as [Ht|Ht]; [specialize (Mx _ Ht)|apply in_app_iff in Ht; destruct Ht as [Ht|Ht]; [specialize (My _ Ht)|specialize (Mz _ Ht)]]; lia.
  - assert (Eb:b=Znth hy y 0) by (destruct Cy as [[? ?]|[? ?]]; [assumption|lia]). subst b.
    split.
    + unfold WormRemaining. rewrite (worm_suffix_cons__drain_transition y hy ltac:(lia)). rewrite !map_app. cbn.
      apply Permutation_sym. apply Permutation_middle.
    + intros w Hw. unfold WormRemaining in Hw. apply in_map_iff in Hw. destruct Hw as [t [<- Ht]].
      apply in_app_iff in Ht. destruct Ht as [Ht|Ht]; [specialize (Mx _ Ht)|apply in_app_iff in Ht; destruct Ht as [Ht|Ht]; [specialize (My _ Ht)|specialize (Mz _ Ht)]]; lia.
  - assert (Ec:c=Znth hz z 0) by (destruct Cz as [[? ?]|[? ?]]; [assumption|lia]). subst c.
    split.
    + unfold WormRemaining. rewrite (worm_suffix_cons__drain_transition z hz ltac:(lia)). rewrite !map_app. cbn.
      rewrite app_assoc. apply Permutation_sym. rewrite app_assoc. apply Permutation_middle.
    + intros w Hw. unfold WormRemaining in Hw. apply in_map_iff in Hw. destruct Hw as [t [<- Ht]].
      apply in_app_iff in Ht. destruct Ht as [Ht|Ht]; [specialize (Mx _ Ht)|apply in_app_iff in Ht; destruct Ht as [Ht|Ht]; [specialize (My _ Ht)|specialize (Mz _ Ht)]]; lia.
Qed.
Lemma worm_drain_snoc__drain_transition : forall input q u v cuts fs old new k,
  decreasing fs ->
  (forall x y, In x fs /\ In y old -> y<=x) ->
  WormRun input q u v cuts (fs++old) ->
  Permutation old (k::new) -> (forall w, In w old -> w<=k) ->
  decreasing (fs++[k]) /\ WormRun input q u v cuts ((fs++[k])++new) /\
  (forall x y, In x (fs++[k]) /\ In y new -> y<=x) /\
  (forall y, In y new -> In y old).
Proof.
  intros input q u v cuts fs old new k Hd Hcross Hr Hp Hmax.
  assert (Hk:In k old) by (eapply Permutation_in; [apply Permutation_sym; exact Hp|simpl; auto]).
  assert (Hsub:forall y, In y new -> In y old).
  { intros y Hy. eapply Permutation_in; [apply Permutation_sym; exact Hp|simpl; auto]. }
  split.
  - apply (proj2 (decreasing_app fs [k])). split; [exact Hd|]. split; [exact I|].
    intros x y Hx Hy. simpl in Hy. destruct Hy as [<-|[]]. specialize (Hcross x k (conj Hx Hk)). lia.
  - split.
    + destruct Hr as [states [Hs [Hi [Hend Hsteps]]]]. exists states. split; [exact Hs|]. split; [exact Hi|]. split; [|exact Hsteps].
      eapply Permutation_trans; [exact Hend|]. rewrite <- app_assoc. simpl. apply Permutation_app_head. exact Hp.
    + split; [|exact Hsub]. intros x y [Hx Hy]. apply in_app_iff in Hx. destruct Hx as [Hx|Hx].
      * apply Hcross. split; [exact Hx|apply Hsub; exact Hy].
      * simpl in Hx. destruct Hx as [<-|[]]. apply Hmax. apply Hsub. exact Hy.
Qed.
Lemma worm_histogram_increment__histogram_transition :
  forall xs fs i x, 0 <= i -> 0 <= x < Zlength fs ->
  x = Znth i xs 0 -> WormHistogram xs fs 0 i ->
  WormHistogram xs (replace_Znth x (Znth x fs 0 + 1) fs) 0 (i+1).
Proof.
  intros xs fs i x Hi Hx Hread Hhist y Hy.
  rewrite Zlength_replace_Znth in Hy.
  rewrite sum_Z_range_extend_right by lia.
  destruct (Z.eq_dec x y) as [Heq|Hne].
  - subst y. rewrite Znth_replace_Znth_Same by lia.
    rewrite <- Hread. destruct (Z.eq_dec x x); [|contradiction].
    rewrite <- (Hhist x Hx). reflexivity.
  - rewrite Znth_replace_Znth_Diff by lia.
    rewrite <- Hread. destruct (Z.eq_dec x y); [contradiction|].
    rewrite Z.add_0_r. apply Hhist. exact Hy.
Qed.
Lemma worm_sort_finish__sort_final : forall original current frequency i value,
  value < 0 -> Zlength current = Zlength original ->
  WormSortRemaining original current frequency i value ->
  i = Zlength original /\ Permutation original current /\ decreasing current /\
  (forall x, 0 <= x < Zlength frequency -> Znth x frequency 0 = 0).
Proof.
  intros original current frequency i value Hneg Hlen
    (rest & Hperm & Hdec & Hprefix & Hrest & Hhist & Hsize).
  assert (Hnil : rest = nil).
  { destruct rest as [|a rest]; [reflexivity|].
    inversion Hrest; lia. }
  subst rest. rewrite Zlength_nil in Hsize.
  assert (Hi : i = Zlength original) by lia.
  assert (Hfull : sublist 0 i current = current).
  { apply sublist_self. lia. }
  rewrite Hfull, app_nil_r in Hperm. rewrite Hfull in Hdec.
  split; [exact Hi|]. split; [exact Hperm|]. split; [exact Hdec|].
  intros x Hx. unfold WormHistogram in Hhist.
  rewrite (Hhist x Hx), Zlength_nil.
  apply sum_Z_range_empty. lia.
Qed.
Lemma head_in_suffix__child_safety : forall (xs:list Z) h,
  0<=h<Zlength xs -> In (Znth h xs 0) (sublist h (Zlength xs) xs).
Proof.
  intros xs h Hh.
  replace (Znth h xs 0) with (Znth 0 (sublist h (Zlength xs) xs) 0).
  - apply Znth_In_Zlength. rewrite Zlength_sublist by lia. lia.
  - rewrite Znth_sublist by lia. f_equal; lia.
Qed.
Lemma candidate_ranges__child_safety : forall xs ls rs h0 h1 h2 a b c growth,
  0<=h0 -> 0<=h1 -> 0<=h2 -> growth<=1400000000 ->
  h0+h1+h2 < Zlength xs+Zlength ls+Zlength rs ->
  WormCandidates xs ls rs h0 h1 h2 a b c ->
  (forall z, In z (WormRemaining xs ls rs h0 h1 h2 growth) -> 0<=z<=1500000000) ->
  (b<=a /\ c<=a -> 0<=a+growth<=1500000000) /\
  (a<=b /\ c<=b -> 0<=b+growth<=1500000000) /\
  (a<=c /\ b<=c -> 0<=c+growth<=1500000000).
Proof.
  intros xs ls rs h0 h1 h2 a b c growth H0 H1 H2 Hg Hcount [Ha [Hb Hc]] Hr.
  assert (Ra : (0<=a+growth<=1500000000) \/ (h0=Zlength xs /\ a= -2000000000)).
  { destruct Ha as [[Hh ->]|Hempty]; [left|right; exact Hempty].
    apply Hr. unfold WormRemaining. apply in_map_iff. exists (Znth h0 xs 0). split; [reflexivity|]. apply in_or_app. left.
    apply head_in_suffix__child_safety; lia. }
  assert (Rb : (0<=b+growth<=1500000000) \/ (h1=Zlength ls /\ b= -2000000000)).
  { destruct Hb as [[Hh ->]|Hempty]; [left|right; exact Hempty].
    apply Hr. unfold WormRemaining. apply in_map_iff. exists (Znth h1 ls 0). split; [reflexivity|]. apply in_or_app. right.
    apply in_or_app. left. apply head_in_suffix__child_safety; lia. }
  assert (Rc : (0<=c+growth<=1500000000) \/ (h2=Zlength rs /\ c= -2000000000)).
  { destruct Hc as [[Hh ->]|Hempty]; [left|right; exact Hempty].
    apply Hr. unfold WormRemaining. apply in_map_iff. exists (Znth h2 rs 0). split; [reflexivity|]. apply in_or_app. right.
    apply in_or_app. right. apply head_in_suffix__child_safety; lia. }
  clear Hr Ha Hb Hc.
  destruct Ra as [Ra|[Ra Ea]]; destruct Rb as [Rb|[Rb Eb]];
    destruct Rc as [Rc|[Rc Ec]]; repeat split; intros; lia.
Qed.
Lemma worm_split_range__child_safety : forall x u v,
  0<=x<=1500000000 -> 0<u<v ->
  Z.quot (x*u) v = x*u/v /\
  0<=x*u/v<=x /\ 0<=x-x*u/v<=x.
Proof.
  intros x u v Hx Huv.
  assert (Hp : 0<=x*u) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hle : x*u<=x*v) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (Hd : 0<=x*u/v<=x).
  { split; [apply Z.div_pos|apply Z.div_le_upper_bound]; lia. }
  rewrite AUXLib.int_auto.zdiv_equiv by lia.

  repeat split; lia.
Qed.
Lemma worm_head_in__left_key_safety (l:list Z) h :
  0<=h<Zlength l -> In (Znth h l 0) (sublist h (Zlength l) l).
Proof.
  intros Hh.
  rewrite (sublist_split h (Zlength l) (h+1) l) by lia.
  rewrite (sublist_single 0 h l) by lia.
  apply in_or_app. left. simpl. auto.
Qed.
Lemma worm_candidate_range__left_key_safety xs ls rs h0 h1 h2 a b c growth key step :
  WormCandidates xs ls rs h0 h1 h2 a b c ->
  0<=h0 -> 0<=h1 -> 0<=h2 -> 1<=Zlength xs ->
  Zlength ls=step -> Zlength rs=step -> h0+h1+h2=step ->
  growth<=1400000000 ->
  (forall z, In z (WormRemaining xs ls rs h0 h1 h2 growth) -> 0<=z<=1500000000) ->
  (key=a \/ key=b \/ key=c) -> a<=key -> b<=key -> c<=key ->
  0<=key+growth<=1500000000.
Proof.
  intros [Ha [Hb Hc]] H0 H1 H2 Hn Hl Hr Hsum Hg Hrange Hkey Hka Hkb Hkc.
  assert (Ra: (h0<Zlength xs /\ 0<=a+growth<=1500000000) \/
               (h0=Zlength xs /\ a= -2000000000)).
  { destruct Ha as [[Hlt ->]|He]; [left; split; [exact Hlt|]|exact (or_intror He)].
    apply Hrange. unfold WormRemaining. apply in_map_iff. exists (Znth h0 xs 0). split; [reflexivity|].
    apply in_or_app. left. apply worm_head_in__left_key_safety. lia. }
  assert (Rb: (h1<Zlength ls /\ 0<=b+growth<=1500000000) \/
               (h1=Zlength ls /\ b= -2000000000)).
  { destruct Hb as [[Hlt ->]|He]; [left; split; [exact Hlt|]|exact (or_intror He)].
    apply Hrange. unfold WormRemaining. apply in_map_iff. exists (Znth h1 ls 0). split; [reflexivity|].
    apply in_or_app. right. apply in_or_app. left.
    apply worm_head_in__left_key_safety. lia. }
  assert (Rc: (h2<Zlength rs /\ 0<=c+growth<=1500000000) \/
               (h2=Zlength rs /\ c= -2000000000)).
  { destruct Hc as [[Hlt ->]|He]; [left; split; [exact Hlt|]|exact (or_intror He)].
    apply Hrange. unfold WormRemaining. apply in_map_iff. exists (Znth h2 rs 0). split; [reflexivity|].
    apply in_or_app. right. apply in_or_app. right.
    apply worm_head_in__left_key_safety. lia. }
  clear Ha Hb Hc Hrange.
  destruct Ra as [[? ?]|[? ?]]; destruct Rb as [[? ?]|[? ?]];
  destruct Rc as [[? ?]|[? ?]]; destruct Hkey as [Hkey|[Hkey|Hkey]]; subst key; lia.
Qed.
Lemma worm_split_range__left_key_safety x u v :
  0<=x<=1500000000 -> 0<u<v ->
  Z.quot (x*u) v=x*u/v /\ 0<=x*u/v<=x.
Proof.
  intros Hx Huv.
  assert (Hprod:0<=x*u) by (apply Z.mul_nonneg_nonneg; lia).
  split.
  - apply Z.quot_div_nonneg; lia.
  - split.
    + apply Z.div_pos; lia.
    + apply Z.div_le_upper_bound; [lia|].
      rewrite (Z.mul_comm v x). apply Z.mul_le_mono_nonneg_l; lia.
Qed.
Lemma worm_growth_next__left_key_safety growth step m q :
  0<=step<m -> m<=7000000 -> 0<=q<=200 -> growth=step*q ->
  0<=growth+q<=1400000000.
Proof.
  intros Hs Hm Hq ->.
  replace (step*q+q) with ((step+1)*q) by ring.
  split; [apply Z.mul_nonneg_nonneg; lia|].
  eapply Z.le_trans with (m:=7000000*q).
  - apply Z.mul_le_mono_nonneg_r; lia.
  - change (7000000*q<=7000000*200).
    apply Z.mul_le_mono_nonneg_l; lia.
Qed.
Lemma worm_head_member__right_key_safety : forall (l:list Z) h,
  0<=h<Zlength l -> In (Znth h l 0) (sublist h (Zlength l) l).
Proof.
  intros l h H.
  rewrite (sublist_split h (Zlength l) (h+1) l) by lia.
  rewrite (sublist_single 0 h l) by lia.
  apply in_or_app. left. simpl. auto.
Qed.
Lemma worm_selected_range__right_key_safety : forall xs ls rs h0 h1 h2 a b c k growth,
  0<=h0<=Zlength xs -> 0<=h1<=Zlength ls -> 0<=h2<=Zlength rs ->
  h0+h1+h2 < Zlength xs+Zlength ls+Zlength rs ->
  (forall t, 0<=t<Zlength xs -> -1400000000<=Znth t xs 0) ->
  (forall t, 0<=t<Zlength ls -> -1400000000<=Znth t ls 0) ->
  (forall t, 0<=t<Zlength rs -> -1400000000<=Znth t rs 0) ->
  WormCandidates xs ls rs h0 h1 h2 a b c ->
  a<=k -> b<=k -> c<=k -> (k=a \/ k=b \/ k=c) ->
  (forall z, In z (WormRemaining xs ls rs h0 h1 h2 growth) -> 0<=z<=1500000000) ->
  0<=k+growth<=1500000000.
Proof.
  intros xs ls rs h0 h1 h2 a b c k growth H0 H1 H2 Hne B0 B1 B2 HC Ha Hb Hc Hsel HR.
  unfold WormCandidates in HC. destruct HC as [CA [CB CC]].
  assert (Hreal : -2000000000<k).
  { destruct CA as [[LA EA]|[LA EA]];
    destruct CB as [[LB EB]|[LB EB]];
    destruct CC as [[LC EC]|[LC EC]];
    try (pose proof (B0 h0 ltac:(lia)); lia);
    try (pose proof (B1 h1 ltac:(lia)); lia);
    try (pose proof (B2 h2 ltac:(lia)); lia); lia. }
  apply HR. unfold WormRemaining. apply in_map_iff.
  exists k. split; [reflexivity|].
  destruct Hsel as [E|[E|E]]; subst k.
  - destruct CA as [[L E]|[L E]]; [|lia]. rewrite E.
    apply in_or_app. left. apply worm_head_member__right_key_safety. lia.
  - destruct CB as [[L E]|[L E]]; [|lia]. rewrite E.
    apply in_or_app. right. apply in_or_app. left.
    apply worm_head_member__right_key_safety. lia.
  - destruct CC as [[L E]|[L E]]; [|lia]. rewrite E.
    apply in_or_app. right. apply in_or_app. right.
    apply worm_head_member__right_key_safety. lia.
Qed.
Lemma worm_split_range__right_key_safety : forall x u v,
  0<=x<=1500000000 -> 0<u<v ->
  0<=x*u/v<=x /\ 0<=x-x*u/v<=x.
Proof.
  intros x u v Hx Huv.
  assert (Hp : 0<=x*u) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hq : 0<=x*u/v) by (apply Z.div_pos; lia).
  assert (Hmul : x*u <= x*v).
  { apply Z.mul_le_mono_nonneg_l; lia. }
  assert (Hle : x*u/v<=x).
  { apply Z.div_le_upper_bound; lia. }
  lia.
Qed.
Lemma nil_length__phase_switch : forall l:list Z, Zlength l=0 -> l=nil.
Proof. intros [|a l] H; auto. rewrite Zlength_cons in H. pose proof (Zlength_nonneg l). lia. Qed.
Lemma worm_run_zero__battle_initialization : forall input q u v,
  WormRun input q u v [] input.
Proof.
  intros. unfold WormRun. exists [input].
  rewrite !Zlength_cons, !Zlength_nil. simpl.
  repeat split; try apply Permutation_refl; try lia.
Qed.
Lemma worm_remaining_zero__battle_initialization : forall xs,
  WormRemaining xs [] [] 0 0 0 0 = xs.
Proof.
  intros xs. unfold WormRemaining.
  rewrite (sublist_self xs (Zlength xs)) by reflexivity.
  simpl. rewrite app_nil_r.
  transitivity (map (fun z : Z => z) xs).
  - apply map_ext. intros; lia.
  - apply map_id.
Qed.
Lemma worm_initial_bounds__battle_initialization : forall xs n,
  Zlength xs=n ->
  (forall t, 0<=t<n -> 0<=Znth t xs 0<=100000000) ->
  forall z, In z xs -> 0<=z<=1500000000.
Proof.
  intros xs n Hlen Hb z Hin.
  apply In_nth with (d:=0) in Hin. destruct Hin as [i [Hi Heq]].
  specialize (Hb (Z.of_nat i)).
  assert (Hrange: 0<=Z.of_nat i<n).
  { rewrite <- Hlen, Zlength_correct. lia. }
  specialize (Hb Hrange). unfold Znth in Hb.
  rewrite Nat2Z.id in Hb. rewrite Heq in Hb. lia.
Qed.
Lemma worm_result_input_permutation__result_wrappers :
  forall original sorted q u v cuts final,
    Permutation original sorted ->
    WormResult sorted q u v cuts final ->
    WormResult original q u v cuts final.
Proof.
  intros original sorted q u v cuts final Hperm [Hrun Hdec].
  split; [|exact Hdec].
  destruct Hrun as [states [Hlen [Hfirst [Hlast Hsteps]]]].
  exists states. split; [exact Hlen|].
  split; [eapply Permutation_trans; eassumption|].
  split; assumption.
Qed.
