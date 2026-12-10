From Stdlib Require Import ZArith List Bool.
Require Import AUXLib.ListLib.
Require Import MaxMinLib.MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* A plan is an ordered list of nonempty half-open intervals, one per day.
   Exact coverage is equivalent to a legal filling schedule: before any day,
   every covered cell still has at least that day's one outstanding unit. *)
Definition RoadCover (depths : list Z) (plan : list (Z * Z)) : Prop :=
  Forall (fun lr => 0 <= fst lr < snd lr /\ snd lr <= Zlength depths) plan /\
  forall i, 0 <= i < Zlength depths ->
    Znth i depths 0 =
      AUXLib.ListLib.sum
        (map (fun lr => if (fst lr <=? i) && (i <? snd lr) then 1 else 0) plan).

Definition MinimumRoadDays (depths : list Z) (days : Z) : Prop :=
  min_value_of_subset Z.le (RoadCover depths)
    (fun plan : list (Z * Z) => Zlength plan) days.

From Stdlib Require Import Lia.
Lemma nth_bounds__optimality : forall l i,
 Forall (Z.le 0) l -> Forall (Z.ge 10000) l ->
 0 <= Znth i l 0 <= 10000.
Proof.
 intros l i Hlo Hhi. unfold Znth.
 split.
 - pose proof (proj1 (@List.Forall_forall Z (Z.le 0) l) Hlo) as Hlow. destruct (lt_dec (Z.to_nat i) (length l)).
   + apply Hlow. apply nth_In; auto.
   + rewrite nth_overflow by lia. lia.
 - pose proof (proj1 (@List.Forall_forall Z (Z.ge 10000) l) Hhi) as Hhigh. destruct (lt_dec (Z.to_nat i) (length l)).
   + specialize (Hhigh _ (nth_In l 0 l0)). lia.
   + rewrite nth_overflow by lia. lia.
Qed.
Lemma sum_map_01__optimality : forall (p:list(Z*Z)) (f:(Z*Z)->bool),
 0 <= sum (map (fun x => if f x then 1 else 0) p).
Proof.
 intros p f; induction p as [|a p IH]. - change (0 <= 0). lia. - change (0 <= (if f a then 1 else 0) + sum (map (fun x => if f x then 1 else 0) p)). destruct (f a); lia.
Qed.
Lemma end_at_last__optimality : forall a b n,
 0 < n -> 0 <= a < b -> b <= n ->
 (if (a <=? n-1) && (n-1 <? b) then 1 else 0) =
 (if b =? n then 1 else 0).
Proof.
 intros. repeat match goal with
 | |- context[Z.leb ?x ?y] => destruct (Z.leb_spec x y)
 | |- context[Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
 | |- context[Z.eqb ?x ?y] => destruct (Z.eqb_spec x y)
 end; simpl; lia.
Qed.
Lemma same_hit_extended__optimality : forall a b n i,
 0 <= a < b -> b <= n -> 0 <= i < n -> b=n ->
 (if (a <=? i) && (i <? n+1) then 1 else 0) =
 (if (a <=? i) && (i <? b) then 1 else 0).
Proof.
 intros. subst b. repeat match goal with
 | |- context[Z.leb ?x ?y] => destruct (Z.leb_spec x y)
 | |- context[Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
 end; simpl; lia.
Qed.
Lemma extension_selection__optimality : forall p n t,
 0 < n ->
 Forall (fun lr:Z*Z => 0<=fst lr<snd lr /\ snd lr<=n) p ->
 0<=t<=sum(map(fun lr:Z*Z=>if snd lr =? n then 1 else 0)p) ->
 exists q,
 Forall2 (fun lr lr':Z*Z => lr'=lr \/
   (snd lr=n /\ lr'=(fst lr,n+1))) p q /\
 sum(map(fun lr:Z*Z=>if (fst lr <=? n)&&(n <? snd lr) then 1 else 0)q)=t.
Proof.
 induction p as [|[a b] p IH]; intros n t Hn Hp Ht.
 - change (0 <= t <= 0) in Ht. exists []; split; [apply List.Forall2_nil|change (0=t);lia].
 - inversion Hp as [|lr tail Hab Htail]; subst. cbn in Hab.
   change (0<=t<=(if b =? n then 1 else 0)+sum(map(fun lr:Z*Z=>if snd lr =? n then 1 else 0)p)) in Ht.
   destruct (Z.eq_dec b n) as [Heq|Hneq].
   + subst b. rewrite Z.eqb_refl in Ht.
     destruct (Z_lt_ge_dec 0 t) as [Hpos|Hzero].
     * destruct (IH n (t-1) Hn Htail ltac:(lia)) as [q [Hq Hcount]].
       exists ((a,n+1)::q). split.
       -- constructor; [right;split;reflexivity|exact Hq].
       -- cbn [AUXLib.ListLib.sum map fold_right fst snd]. fold sum.
          assert ((a <=? n)=true) by (apply Z.leb_le;lia).
          assert ((n <? n+1)=true) by (apply Z.ltb_lt;lia).
          rewrite H,H0. change (1+sum(map(fun lr:Z*Z=>if (fst lr <=? n)&&(n <? snd lr) then 1 else 0)q)=t). rewrite Hcount. lia.
     * assert (t=0) by lia. subst t.
       pose proof (sum_map_01__optimality p (fun lr=>snd lr =? n)).
       destruct (IH n 0 Hn Htail ltac:(lia)) as [q [Hq Hcount]].
       exists ((a,n)::q). split.
       -- constructor; [left;reflexivity|exact Hq].
       -- cbn [AUXLib.ListLib.sum map fold_right fst snd]. fold sum. rewrite Z.ltb_irrefl. rewrite andb_false_r. cbn. exact Hcount.
   + assert ((b =? n)=false) by (apply Z.eqb_neq;exact Hneq).
     rewrite H in Ht. cbn in Ht.
     destruct (IH n t Hn Htail Ht) as [q [Hq Hcount]].
     exists ((a,b)::q). split.
     * constructor; [left;reflexivity|exact Hq].
     * cbn [AUXLib.ListLib.sum map fold_right fst snd]. fold sum.
       assert ((n <? b)=false) by (apply Z.ltb_ge;lia).
       rewrite H0,andb_false_r. cbn. exact Hcount.
Qed.
Lemma nth_app_old__optimality : forall l r i,
 0<=i<Zlength l -> Znth i (l++r) 0=Znth i l 0.
Proof.
 intros. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia.
Qed.
Lemma nth_app_last__optimality : forall l v,
 Znth (Zlength l) (l++[v]) 0=v.
Proof.
 intros. unfold Znth. rewrite Zlength_correct, Nat2Z.id.
 rewrite app_nth2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma extension_properties__optimality : forall p q n,
 Forall (fun lr:Z*Z => 0<=fst lr<snd lr /\ snd lr<=n) p ->
 Forall2 (fun lr lr':Z*Z => lr'=lr \/
   (snd lr=n /\ lr'=(fst lr,n+1))) p q ->
 Forall (fun lr:Z*Z => 0<=fst lr<snd lr /\ snd lr<=n+1) q /\
 Zlength q=Zlength p /\
 forall i, 0<=i<n ->
 sum(map(fun lr:Z*Z=>if (fst lr<=?i)&&(i<?snd lr) then 1 else 0)q)=
 sum(map(fun lr:Z*Z=>if (fst lr<=?i)&&(i<?snd lr) then 1 else 0)p).
Proof.
 intros p q n Hp Hr. induction Hr as [|[a b] [a' b'] p q Hrel Hr IH].
 - split; [constructor|]. split; [reflexivity|intros;reflexivity].
 - inversion Hp as [|z zs Hab Htail];subst. cbn in Hab,Hrel.
   destruct (IH Htail) as [Hvalid [Hlength Hcount]].
   split.
   + constructor; [|exact Hvalid]. cbn.
     destruct Hrel as [Hsame|[Hend Hext]]; inversion Hsame || inversion Hext; subst; cbn;lia.
   + split.
     * rewrite !Zlength_cons. lia.
     * intros i Hi. change
       ((if (a'<=?i)&&(i<?b') then 1 else 0)+sum(map(fun lr:Z*Z=>if (fst lr<=?i)&&(i<?snd lr) then 1 else 0)q)=
        (if (a<=?i)&&(i<?b) then 1 else 0)+sum(map(fun lr:Z*Z=>if (fst lr<=?i)&&(i<?snd lr) then 1 else 0)p)).
       rewrite Hcount by exact Hi. f_equal.
       destruct Hrel as [Hsame|[Hend Hext]].
       -- inversion Hsame;reflexivity.
       -- inversion Hext;subst. apply same_hit_extended__optimality;lia.
Qed.
Lemma sum_repeat_map__optimality : forall (x:Z*Z) f k,
 sum(map f (repeat x k))=Z.of_nat k*f x.
Proof.
 intros x f k. induction k as [|k IH].
 - change (0=0*f x). lia.
 - change (f x+sum(map f(repeat x k))=Z.of_nat(S k)*f x).
   rewrite IH, Nat2Z.inj_succ. nia.
Qed.
Lemma append_cover_upper__optimality : forall l p v,
 0<Zlength l -> 0<=v -> RoadCover l p ->
 exists q, RoadCover (l++[v]) q /\
 Zlength q=Zlength p+Z.max 0 (v-Znth (Zlength l-1) l 0).
Proof.
 intros l p v Hn Hv [Hvalid Hcov].
 set (n:=Zlength l) in *.
 set (d:=Znth (n-1) l 0).
 assert (Hd : d=sum(map(fun lr:Z*Z=>if snd lr =? n then 1 else 0)p)).
 { unfold d. rewrite Hcov by lia. f_equal. apply map_ext_in.
   intros [a b] Hin. apply (proj1 (List.Forall_forall _ _) Hvalid) in Hin.
   cbn in *. apply end_at_last__optimality;lia. }
 assert (Hd0:0<=d) by (rewrite Hd;apply sum_map_01__optimality).
 destruct (extension_selection__optimality p n (Z.min d v) Hn Hvalid ltac:(lia)) as [q [Hrel Hnew]].
 destruct (extension_properties__optimality p q n Hvalid Hrel) as [Hq [Hlen Hold]].
 set (extra:=Z.max 0 (v-d)).
 exists (q++repeat (n,n+1) (Z.to_nat extra)). split.
 - split.
   + rewrite Forall_app. split.
     * rewrite Zlength_app,Zlength_cons,Zlength_nil. cbn. unfold n in Hq. exact Hq.
     * assert (Hone : 0 <= fst (n,n+1) < snd (n,n+1) /\ snd (n,n+1) <= Zlength (l++[v])). { rewrite Zlength_app,Zlength_cons,Zlength_nil. cbn. unfold n in *. lia. } induction (Z.to_nat extra); constructor; auto.
   + intros i Hi. rewrite Zlength_app,Zlength_cons,Zlength_nil in Hi. cbn in Hi.
     rewrite map_app,sum_app,sum_repeat_map__optimality.
     assert (Hextra:Z.of_nat(Z.to_nat extra)=extra) by (rewrite Z2Nat.id;unfold extra;lia).
     rewrite Hextra. cbn [fst snd].
     destruct (Z_lt_ge_dec i n) as [Hlt|Hge].
     * rewrite nth_app_old__optimality by (unfold n in *;lia).
       rewrite Hold by lia. rewrite <- Hcov by (unfold n in *;lia).
       assert ((n<=?i)=false) by(apply Z.leb_gt;lia).
       rewrite H. cbn. lia.
     * assert (i=n) by lia. subst i.
       unfold n at 1. rewrite nth_app_last__optimality.
       rewrite Hnew. rewrite Z.leb_refl.
       assert ((n<?n+1)=true) by(apply Z.ltb_lt;lia). rewrite H. cbn.
       unfold extra. lia.
 - assert (Hr: Zlength (repeat (n,n+1) (Z.to_nat extra))=extra). { rewrite Zlength_correct,repeat_length,Z2Nat.id; unfold extra;lia. } rewrite Zlength_app,Hlen,Hr. unfold extra,d. reflexivity.
Qed.
Lemma clip_hit__optimality : forall a b n i,
 0<=a<b -> a<n -> 0<=i<n ->
 (if (a<=?i)&&(i<?Z.min b n) then 1 else 0)=
 (if (a<=?i)&&(i<?b) then 1 else 0).
Proof.
 intros. destruct (Z_le_gt_dec b n).
 - rewrite Z.min_l by lia. reflexivity.
 - rewrite Z.min_r by lia. repeat match goal with
   | |- context[Z.leb ?x ?y] => destruct (Z.leb_spec x y)
   | |- context[Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
   end; simpl;lia.
Qed.
Lemma adjacent_hit_le__optimality : forall a b n,
 a<n ->
 (if (a<=?n)&&(n<?b) then 1 else 0)<=
 (if (a<=?n-1)&&(n-1<?b) then 1 else 0).
Proof.
 intros. repeat match goal with
 | |- context[Z.leb ?x ?y] => destruct (Z.leb_spec x y)
 | |- context[Z.ltb ?x ?y] => destruct (Z.ltb_spec x y)
 end; simpl;lia.
Qed.
Lemma clipping__optimality : forall p n,
 0<n ->
 Forall(fun lr:Z*Z=>0<=fst lr<snd lr /\ snd lr<=n+1)p ->
 exists q,
 Forall(fun lr:Z*Z=>0<=fst lr<snd lr /\ snd lr<=n)q /\
 (forall i,0<=i<n ->
 sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)q)=
 sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)p)) /\
 Zlength q<=Zlength p /\
 sum(map(fun lr:Z*Z=>if(fst lr<=?n)&&(n<?snd lr)then 1 else 0)p)<=
 Zlength p-Zlength q+
 sum(map(fun lr:Z*Z=>if(fst lr<=?n-1)&&(n-1<?snd lr)then 1 else 0)p).
Proof.
 induction p as [|[a b] p IH];intros n Hn Hp.
 - exists []; repeat split; try constructor; intros; change (0=0) || change (0<=0);lia.
 - inversion Hp as [|x xs Hab Htail];subst. cbn in Hab.
   destruct(IH n Hn Htail)as[q[Hvalid[Hcount[Hlength Hbound]]]].
   destruct(Z_lt_ge_dec a n)as[Hlt|Hge].
   + exists((a,Z.min b n)::q). split.
     * constructor;[cbn;lia|exact Hvalid].
     * split.
       -- intros i Hi.
          change((if(a<=?i)&&(i<?Z.min b n)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)q)=
           (if(a<=?i)&&(i<?b)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)p)).
          rewrite clip_hit__optimality by lia. rewrite Hcount by lia. reflexivity.
       -- rewrite !Zlength_cons. split;[lia|].
          change((if(a<=?n)&&(n<?b)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?n)&&(n<?snd lr)then 1 else 0)p)<=
          Zlength p+1-(Zlength q+1)+((if(a<=?n-1)&&(n-1<?b)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?n-1)&&(n-1<?snd lr)then 1 else 0)p))).
          pose proof(adjacent_hit_le__optimality a b n Hlt). lia.
   + exists q. split;[exact Hvalid|]. split.
     * intros i Hi. rewrite Hcount by lia.
       change(sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)p)=
       (if(a<=?i)&&(i<?b)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?i)&&(i<?snd lr)then 1 else 0)p)).
       assert((a<=?i)=false)by(apply Z.leb_gt;lia) . rewrite H. cbn. reflexivity.
     * rewrite Zlength_cons. split;[lia|].
       assert(Ha:a=n)by lia. assert(Hb:b=n+1)by lia. subst a b.
       change((if(n<=?n)&&(n<?n+1)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?n)&&(n<?snd lr)then 1 else 0)p)<=
       Zlength p+1-Zlength q+((if(n<=?n-1)&&(n-1<?n+1)then 1 else 0)+sum(map(fun lr:Z*Z=>if(fst lr<=?n-1)&&(n-1<?snd lr)then 1 else 0)p))).
       rewrite Z.leb_refl.
       assert(H1:(n<?n+1)=true)by(apply Z.ltb_lt;lia).
       assert(H2:(n<=?n-1)=false)by(apply Z.leb_gt;lia).
       rewrite H1,H2. change(1+sum(map(fun lr:Z*Z=>if(fst lr<=?n)&&(n<?snd lr)then 1 else 0)p)<=Zlength p+1-Zlength q+sum(map(fun lr:Z*Z=>if(fst lr<=?n-1)&&(n-1<?snd lr)then 1 else 0)p)). lia.
Qed.
Lemma append_cover_lower__optimality : forall l p v,
 0<Zlength l -> RoadCover (l++[v]) p ->
 exists q,RoadCover l q /\
 Zlength q+Z.max 0(v-Znth(Zlength l-1)l 0)<=Zlength p.
Proof.
 intros l p v Hn [Hvalid Hcover]. set(n:=Zlength l)in *.
 rewrite Zlength_app,Zlength_cons,Zlength_nil in Hvalid. cbn in Hvalid.
 destruct(clipping__optimality p n Hn Hvalid)as[q[Hq[Hcount[Hlength Hbound]]]].
 exists q. split.
 - split;[exact Hq|]. intros i Hi. rewrite Hcount by(unfold n in *;lia).
   rewrite <- Hcover by(rewrite Zlength_app,Zlength_cons,Zlength_nil;cbn;unfold n in *;lia).
   symmetry. apply nth_app_old__optimality;exact Hi.
 - assert(Hnew:v=sum(map(fun lr:Z*Z=>if(fst lr<=?n)&&(n<?snd lr)then 1 else 0)p)).
   { rewrite <- Hcover by(rewrite Zlength_app,Zlength_cons,Zlength_nil;cbn;unfold n in *;lia).
     unfold n. symmetry;apply nth_app_last__optimality. }
   assert(Hold:Znth(n-1)l 0=sum(map(fun lr:Z*Z=>if(fst lr<=?n-1)&&(n-1<?snd lr)then 1 else 0)p)).
   { rewrite <- Hcover by(rewrite Zlength_app,Zlength_cons,Zlength_nil;cbn;unfold n in *;lia).
     symmetry;apply nth_app_old__optimality;unfold n in *;lia. }
   fold n. rewrite Hnew,Hold. lia.
Qed.
Lemma nil_min_value__optimality : forall d, MinimumRoadDays [] d -> d=0.
Proof.
 intros d [p [[Hp Hmin] Heq]]. destruct Hp as [Hvalid Hcov].
 destruct p as [|[a b] p].
 - rewrite <- Heq. reflexivity.
 - inversion Hvalid as [|lr tail Hab Ht];subst. cbn in Hab. change (0<=a<b /\ b<=0)in Hab. lia.
Qed.
Lemma singleton_cover_length__optimality : forall p,
 Forall(fun lr:Z*Z=>0<=fst lr<snd lr /\ snd lr<=1)p ->
 sum(map(fun lr:Z*Z=>if(fst lr<=?0)&&(0<?snd lr)then 1 else 0)p)=Zlength p.
Proof.
 induction p as [|[a b]p IH];intros Hp.
 - reflexivity.
 - inversion Hp as[|x xs Hab Htail];subst. cbn in Hab.
   assert(a=0)by lia. assert(b=1)by lia. subst a b.
   change(1+sum(map(fun lr:Z*Z=>if(fst lr<=?0)&&(0<?snd lr)then 1 else 0)p)=Zlength((0,1)::p)).
   rewrite IH by exact Htail. rewrite Zlength_cons. lia.
Qed.
Lemma singleton_minimum__optimality : forall v,0<=v -> MinimumRoadDays [v] v.
Proof.
 intros v Hv. unfold MinimumRoadDays,min_value_of_subset,min_object_of_subset.
 exists(repeat(0,1)(Z.to_nat v)).
 assert(Hlen:Zlength(repeat(0,1)(Z.to_nat v))=v).
 { rewrite Zlength_correct,repeat_length,Z2Nat.id;lia. }
 assert(Hvalid:Forall(fun lr:Z*Z=>0<=fst lr<snd lr /\ snd lr<=Zlength[v])(repeat(0,1)(Z.to_nat v))).
 { clear Hlen. induction(Z.to_nat v);constructor;auto. change(0<=0<1 /\ 1<=1). lia. }
 split;[split|exact Hlen].
 - split;[exact Hvalid|]. intros i Hi. change(0<=i<1)in Hi. assert(i=0)by lia;subst i.
   change(v=sum(map(fun lr:Z*Z=>if(fst lr<=?0)&&(0<?snd lr)then 1 else 0)(repeat(0,1)(Z.to_nat v)))).
   rewrite singleton_cover_length__optimality by exact Hvalid. symmetry;exact Hlen.
 - intros q [Hq Hcov]. specialize(Hcov 0 ltac:(change(0<=0<1);lia)).
   change(v=sum(map(fun lr:Z*Z=>if(fst lr<=?0)&&(0<?snd lr)then 1 else 0)q))in Hcov.
   rewrite singleton_cover_length__optimality in Hcov by exact Hq. lia.
Qed.
Lemma minimum_append__optimality : forall l d v,
 0<Zlength l -> 0<=v -> MinimumRoadDays l d ->
 MinimumRoadDays(l++[v])(d+Z.max 0(v-Znth(Zlength l-1)l 0)).
Proof.
 intros l d v Hn Hv [p [[Hcover Hmin] Hdays]].
 destruct(append_cover_upper__optimality l p v Hn Hv Hcover)as[q[Hq Hlen]].
 unfold MinimumRoadDays,min_value_of_subset,min_object_of_subset.
 exists q. split;[split;[exact Hq|]|lia].
 intros r Hr.
 destruct(append_cover_lower__optimality l r v Hn Hr)as[s[Hs Hlower]].
 specialize(Hmin s Hs). lia.
Qed.
Lemma nth_nonnegative__optimality : forall l i,
 Forall(Z.le 0)l -> 0<=Znth i l 0.
Proof.
 intros l i Hl. unfold Znth.
 destruct(lt_dec(Z.to_nat i)(length l)).
 - apply(proj1(@List.Forall_forall Z (Z.le 0)l)Hl). apply nth_In;auto.
 - rewrite nth_overflow by lia. lia.
Qed.
Lemma prefix_stable__optimality : forall (l:list Z) i,
 Zlength l<=i -> sublist 0 i l=l.
Proof.
 intros l i Hi. unfold sublist. cbn [Z.to_nat]. apply firstn_all2.
 rewrite Zlength_correct in Hi. lia.
Qed.
Lemma road_minimum_prefix_step__optimality : forall input i days,
 Forall (Z.le 0) input -> 0<=i ->
 MinimumRoadDays(sublist 0 i input)days ->
 MinimumRoadDays(sublist 0(i+1)input)
 (days+Z.max 0(Znth i input 0-(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0))).
Proof.
 intros input i days Hnonneg Hi Hmin.
 destruct(Z_lt_ge_dec i (Zlength input))as[Hinside|Houtside].
 - rewrite(sublist_split 0(i+1)i input)by lia.
   rewrite(sublist_single 0 i input)by lia.
   destruct(Z.eq_dec i 0)as[Hz|Hnz].
   + subst i. rewrite Zsublist_nil in * by lia.
     assert(days=0)by(apply nil_min_value__optimality;exact Hmin). subst days.
     cbn. rewrite Z.sub_0_r,Z.max_r by(apply nth_nonnegative__optimality;exact Hnonneg).
     apply singleton_minimum__optimality. apply nth_nonnegative__optimality;exact Hnonneg.
   + assert(Hlen:Zlength(sublist 0 i input)=i)by(rewrite Zlength_sublist;lia).
     assert(Hlast:Znth(Zlength(sublist 0 i input)-1)(sublist 0 i input)0=Znth(i-1)input 0).
     { rewrite Hlen. rewrite Znth_sublist by lia. f_equal;lia. }
     rewrite <- Hlast. apply minimum_append__optimality;try lia.
     * apply nth_nonnegative__optimality;exact Hnonneg.
     * exact Hmin.
 - rewrite prefix_stable__optimality in * by lia.
   assert(Hzero:Znth i input 0=0).
   { unfold Znth. rewrite nth_overflow;[reflexivity|]. rewrite Zlength_correct in Houtside. lia. }
   rewrite Hzero.
   assert(Hprev:0<=(if Z.eq_dec i 0 then 0 else Znth(i-1)input 0)).
   { destruct(Z.eq_dec i 0);[lia|apply nth_nonnegative__optimality;exact Hnonneg]. }
   rewrite Z.max_l by lia. replace(days+0)with days by lia. exact Hmin.
Qed.
Lemma road_height_bounds__initialization_safety : forall input i,
  Forall (Z.le 0) input -> Forall (Z.ge 10000) input ->
  0 <= i -> 0 <= Znth i input 0 <= 10000.
Proof.
  intros input i Hlo Hhi Hi.
  unfold Znth.
  assert (Hnth : forall n, 0 <= nth n input 0 <= 10000).
  { clear i Hi. revert Hlo Hhi.
    induction input as [|x xs IH]; intros Hlo Hhi n; destruct n; simpl; try lia.
    - inversion Hlo; inversion Hhi; subst; lia.
    - inversion Hlo; inversion Hhi; subst; apply IH; assumption. }
  apply Hnth.
Qed.
Lemma road_empty_min__initialization_safety : MinimumRoadDays [] 0.
Proof.
  unfold MinimumRoadDays, min_value_of_subset, min_object_of_subset.
  exists (@nil (Z * Z)). split.
  - split.
    + split; [constructor |]. intros i Hi. rewrite Zlength_nil in Hi. lia.
    + intros plan Hplan. rewrite Zlength_nil. apply Zlength_nonneg.
  - reflexivity.
Qed.
