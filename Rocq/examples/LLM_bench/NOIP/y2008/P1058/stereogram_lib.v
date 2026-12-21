From Stdlib Require Import ZArith List Bool.
Require Import AUXLib.ListLib.
From MaxMinLib Require Import MaxMin.
Import ListNotations.
Local Open Scope Z_scope.

(* The problem sprite, bottom row first; zero is transparent padding. *)
Definition CubePixel (y x : Z) : Z :=
  Znth x (Znth y
    [[43;45;45;45;43;0;0];
     [124;32;32;32;124;47;0];
     [124;32;32;32;124;32;43];
     [43;45;45;45;43;32;124];
     [0;47;32;32;32;47;124];
     [0;0;43;45;45;45;43]] []) 0.

Definition CubeBefore (i j z a b c : Z) : Prop :=
  i < a \/ (i = a /\ (j < b \/ (j = b /\ z < c))).

Definition CubeCovers (hs : list (list Z))
    (m n i j z px py : Z) : Prop :=
  0 <= i < m /\ 0 <= j < n /\
  0 <= z < Znth j (Znth i hs []) 0 /\
  0 <= px - (2*(m-1-i)+4*j) < 7 /\
  0 <= py - (2*(m-1-i)+3*z) < 6 /\
  CubePixel (py-(2*(m-1-i)+3*z)) (px-(2*(m-1-i)+4*j)) <> 0.

(* A static scene definition: quantify covering cubes and choose the foremost.
   It does not execute a painting algorithm. *)
Definition ScenePixel (hs : list (list Z))
    (m n a b c px py v : Z) : Prop :=
  (v = 46 /\ forall i j z,
     CubeBefore i j z a b c -> ~ CubeCovers hs m n i j z px py) \/
  (exists i j z,
     CubeBefore i j z a b c /\ CubeCovers hs m n i j z px py /\
     v = CubePixel (py-(2*(m-1-i)+3*z)) (px-(2*(m-1-i)+4*j)) /\
     forall ii jj zz,
       CubeBefore ii jj zz a b c -> CubeCovers hs m n ii jj zz px py ->
       ~ CubeBefore i j z ii jj zz).

(* Legacy fixed-capacity predicates remain available for the already proved
   helpers below. Runtime-sized C contracts use the explicit-capacity variants. *)
Definition SceneCanvas (hs : list (list Z)) (out : list Z)
    (m n a b c : Z) : Prop :=
  forall q, 0 <= q < 120701 ->
    ScenePixel hs m n a b c (q mod (4*n+2*m+1)) (q/(4*n+2*m+1))
      (Znth q out 0).

Definition SpriteOverlay (old out : list Z) (w ox oy k : Z) : Prop :=
  forall q, 0 <= q < 120701 ->
    let dx := q mod w - ox in let dy := q/w - oy in
    Znth q out 0 =
      if (0 <=? dx) && (dx <? 7) && (0 <=? dy) && (dy <? 6) &&
         (7*dy+dx <? k) && negb (CubePixel dy dx =? 0)
      then CubePixel dy dx else Znth q old 0.

Definition SceneHeight (hs : list (list Z)) (m n upto h : Z) : Prop :=
  max_value_of_subset_with_default Z.le
    (fun q => 0 <= q < upto)
    (fun q => 3*Znth (q mod n) (Znth (q/n) hs []) 0 +
              2*(m-1-q/n)+3) 0 h.

Definition Stereogram (hs : list (list Z)) (out : list Z)
    (m n h : Z) : Prop :=
  SceneCanvas hs out m n m 0 0 /\
  1 <= h /\
  (forall px py v, ScenePixel hs m n m 0 0 px py v -> v <> 46 ->
       0 <= px < 4*n+2*m+1 /\ 0 <= py < h) /\
  (exists px v, ScenePixel hs m n m 0 0 px (h-1) v /\ v <> 46) /\
  (exists py v, ScenePixel hs m n m 0 0 (4*n+2*m) py v /\ v <> 46).

(* Both sides of an overlay use the same explicit physical extent. In
   particular this is independent of either list's length: changing only the
   output-list quantifier would invalidate the old scene-overlay theorem. *)
Definition SceneCanvasSized (hs : list (list Z)) (out : list Z)
    (cap m n a b c : Z) : Prop :=
  forall q, 0 <= q < cap ->
    ScenePixel hs m n a b c (q mod (4*n+2*m+1)) (q/(4*n+2*m+1))
      (Znth q out 0).

Definition SpriteOverlaySized (old out : list Z)
    (cap w ox oy k : Z) : Prop :=
  forall q, 0 <= q < cap ->
    let dx := q mod w - ox in let dy := q/w - oy in
    Znth q out 0 =
      if (0 <=? dx) && (dx <? 7) && (0 <=? dy) && (dy <? 6) &&
         (7*dy+dx <? k) && negb (CubePixel dy dx =? 0)
      then CubePixel dy dx else Znth q old 0.

(* The independent static scene and minimal-rectangle semantics are unchanged;
   only the observed row-major physical extent now matches the exact output. *)
Definition StereogramSized (hs : list (list Z)) (out : list Z)
    (m n h : Z) : Prop :=
  SceneCanvasSized hs out ((4*n+2*m+1)*h) m n m 0 0 /\
  1 <= h /\
  (forall px py v, ScenePixel hs m n m 0 0 px py v -> v <> 46 ->
       0 <= px < 4*n+2*m+1 /\ 0 <= py < h) /\
  (exists px v, ScenePixel hs m n m 0 0 px (h-1) v /\ v <> 46) /\
  (exists py v, ScenePixel hs m n m 0 0 (4*n+2*m) py v /\ v <> 46).


From Stdlib Require Import Lia Classical.
From Stdlib Require Import Lia.
From Stdlib Require Import Lia Psatz.
Lemma cell_index__final_scene : forall n i j,
  0 < n -> 0 <= j < n -> (i*n+j)/n=i /\ (i*n+j) mod n=j.
Proof.
  intros n i j Hn Hj; split; symmetry.
  - apply Z.div_unique with (r:=j); [left; lia|ring].
  - apply Z.mod_unique with (q:=i); [left; lia|ring].
Qed.
Lemma scene_height_extrema__final_scene : forall hs m n h,
  1 <= m -> 1 <= n ->
  (forall i j, 0 <= i < m -> 0 <= j < n ->
     1 <= Znth j (Znth i hs []) 0 <= 100) ->
  SceneHeight hs m n (m*n) h ->
  (forall i j, 0 <= i < m -> 0 <= j < n ->
    3*Znth j (Znth i hs []) 0+2*(m-1-i)+3 <= h) /\
  (exists i j, 0 <= i < m /\ 0 <= j < n /\
    3*Znth j (Znth i hs []) 0+2*(m-1-i)+3 = h).
Proof.
  intros hs m n h Hm Hn Hhs Hheight.
  unfold SceneHeight, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in Hheight.
  destruct Hheight as [[[q [[Hq Hmax] Heq]] Hzero]|[Hdefault Heq]].
  - change (0 <= q < m*n) in Hq.
    assert (Hqm : 0 <= q mod n < n) by (apply Z.mod_pos_bound; lia).
    assert (Hqd : 0 <= q/n < m).
    { split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]. }
    split.
    + intros i j Hi Hj.
      specialize (Hmax (i*n+j) ltac:(change (0 <= i*n+j < m*n); nia)).
      destruct (cell_index__final_scene n i j ltac:(lia) Hj) as [Hd Hr].
      rewrite Hd, Hr in Hmax. lia.
    + exists (q/n), (q mod n). auto.
  - specialize (Hdefault 0 ltac:(change (0 <= 0 < m*n); nia)).
    rewrite Z.div_0_l, Z.mod_0_l in Hdefault by lia.
    pose proof (Hhs 0 0 ltac:(lia) ltac:(lia)). nia.
Qed.
Lemma finite_peak__final_scene : forall (N:nat) (P:Z->Prop),
  (exists q, P q) -> (forall q, P q -> 0 <= q <= Z.of_nat N) ->
  exists q, P q /\ forall r, P r -> r <= q.
Proof.
  induction N as [|N IH]; intros P Hex Hb.
  - destruct Hex as [q Hq]. exists q; split; auto.
    intros r Hr. pose proof (Hb r Hr). pose proof (Hb q Hq). lia.
  - destruct (classic (P (Z.of_nat (S N)))) as [Hp|Hp].
    + exists (Z.of_nat (S N)); split; auto. intros r Hr; apply (Hb r Hr).
    + apply IH; auto. intros q Hq. pose proof (Hb q Hq).
      rewrite Nat2Z.inj_succ in H. split; [lia|].
      assert (Hneq : q <> Z.of_nat (S N)) by (intro He; apply Hp; now rewrite <- He).
      rewrite Nat2Z.inj_succ in Hneq. lia.
Qed.
Lemma cube_pixel_not_dot__final_scene : forall y x,
  0 <= y < 6 -> 0 <= x < 7 -> CubePixel y x <> 46.
Proof.
  intros y x Hy Hx.
  assert (y=0 \/ y=1 \/ y=2 \/ y=3 \/ y=4 \/ y=5) by lia.
  assert (x=0 \/ x=1 \/ x=2 \/ x=3 \/ x=4 \/ x=5 \/ x=6) by lia.
  destruct H as [-> | [-> | [-> | [-> | [-> | ->]]]]];
  destruct H0 as [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]; vm_compute; discriminate.
Qed.
Lemma rank_order__final_scene : forall n i j z ii jj zz,
  1 <= n -> 0 <= j < n -> 0 <= jj < n ->
  0 <= z < 100 -> 0 <= zz < 100 ->
  CubeBefore i j z ii jj zz ->
  100*(n*i+j)+z < 100*(n*ii+jj)+zz.
Proof.
  intros n i j z ii jj zz Hn Hj Hjj Hz Hzz Hbefore.
  unfold CubeBefore in Hbefore.
  destruct Hbefore as [Hi|[-> [Hjlt|[-> Hzlt]]]]; nia.
Qed.
Lemma scene_cover_visible__final_scene : forall hs m n px py,
  1 <= m -> 1 <= n ->
  (forall i j, 0 <= i < m -> 0 <= j < n ->
    Znth j (Znth i hs []) 0 <= 100) ->
  (exists i j z, CubeCovers hs m n i j z px py) ->
  exists v, ScenePixel hs m n m 0 0 px py v /\ v <> 46.
Proof.
  intros hs m n px py Hm Hn Hhs Hex.
  pose (P := fun r => exists i j z,
    CubeCovers hs m n i j z px py /\ r=100*(n*i+j)+z).
  assert (Hnonempty : exists r, P r).
  { destruct Hex as [i [j [z Hc]]]. exists (100*(n*i+j)+z). exists i,j,z; auto. }
  assert (Hbound : forall r, P r -> 0 <= r <= Z.of_nat (Z.to_nat (100*m*n))).
  { intros r [i [j [z [Hc ->]]]].
    destruct Hc as [Hi [Hj [Hz Hrest]]].
    specialize (Hhs i j Hi Hj).
    rewrite Z2Nat.id by nia. nia. }
  destruct (finite_peak__final_scene (Z.to_nat (100*m*n)) P Hnonempty Hbound)
    as [r [[i [j [z [Hc Hr]]]] Hmax]].
  exists (CubePixel (py-(2*(m-1-i)+3*z)) (px-(2*(m-1-i)+4*j))).
  destruct Hc as [Hi [Hj [Hz [Hx [Hy Hpixel]]]]].
  split.
  - right. exists i,j,z. split.
    + unfold CubeBefore. left; lia.
    + split; [unfold CubeCovers; tauto|]. split; [reflexivity|].
      intros ii jj zz Hbefore Hcover Hlater.
      pose proof Hcover as [Hii [Hjj [Hzz Hrest]]].
      pose proof (Hhs i j Hi Hj) as Hzupper.
      pose proof (Hhs ii jj Hii Hjj) as Hzzupper.
      specialize (Hmax (100*(n*ii+jj)+zz) ltac:(exists ii,jj,zz; auto)).
      pose proof (rank_order__final_scene n i j z ii jj zz Hn Hj Hjj
        ltac:(lia) ltac:(lia) Hlater). lia.
  - apply cube_pixel_not_dot__final_scene; auto.
Qed.
Lemma scene_rectangle__final_scene : forall hs out m n h,
  1 <= m -> 1 <= n -> 1 <= h ->
  (forall i j, 0 <= i < m -> 0 <= j < n ->
    1 <= Znth j (Znth i hs []) 0 <= 100) ->
  SceneHeight hs m n (m*n) h -> SceneCanvas hs out m n m 0 0 ->
  Stereogram hs out m n h.
Proof.
  intros hs out m n h Hm Hn Hh Hhs Hheight Hcanvas.
  destruct (scene_height_extrema__final_scene hs m n h Hm Hn Hhs Hheight)
    as [Hall [a [b [Ha [Hb Htop]]]]].
  assert (Hub : forall i j, 0 <= i < m -> 0 <= j < n ->
    Znth j (Znth i hs []) 0 <= 100) by (intros; apply Hhs; auto).
  unfold Stereogram. split; [exact Hcanvas|]. split; [exact Hh|]. split.
  - intros px py v Hscene Hnon.
    destruct Hscene as [[Heq _]|[i [j [z [_ [Hc [Heq Hfront]]]]]]]; [contradiction|].
    destruct Hc as [Hi [Hj [Hz [Hx [Hy Hpixel]]]]].
    pose proof (Hall i j Hi Hj). split; nia.
  - split.
    + assert (Hc : CubeCovers hs m n a b
        (Znth b (Znth a hs []) 0-1) (2*(m-1-a)+4*b+2) (h-1)).
      { pose proof (Hhs a b Ha Hb).
        unfold CubeCovers. repeat split; try lia.
        replace (h-1-(2*(m-1-a)+3*(Znth b (Znth a hs []) 0-1))) with 5 by lia.
        replace (2*(m-1-a)+4*b+2-(2*(m-1-a)+4*b)) with 2 by ring.
        vm_compute. discriminate. }
      destruct (scene_cover_visible__final_scene hs m n
        (2*(m-1-a)+4*b+2) (h-1) Hm Hn Hub
        ltac:(exists a,b,(Znth b (Znth a hs []) 0-1); exact Hc)) as [v Hv].
      exists (2*(m-1-a)+4*b+2),v. exact Hv.
    + assert (Hc : CubeCovers hs m n 0 (n-1) 0 (4*n+2*m) (2*m)).
      { pose proof (Hhs 0 (n-1) ltac:(lia) ltac:(lia)).
        unfold CubeCovers. repeat split; try lia.
        replace (2*m-(2*(m-1-0)+3*0)) with 2 by ring.
        replace (4*n+2*m-(2*(m-1-0)+4*(n-1))) with 6 by ring.
        vm_compute. discriminate. }
      destruct (scene_cover_visible__final_scene hs m n (4*n+2*m) (2*m)
        Hm Hn Hub ltac:(exists 0,(n-1),0; exact Hc)) as [v Hv].
      exists (2*m),v. exact Hv.
Qed.
Lemma prefix_step__scene_step : forall ii jj zz i j z,
  CubeBefore ii jj zz i j (z+1) <->
  CubeBefore ii jj zz i j z \/ (ii=i /\ jj=j /\ zz=z).
Proof. unfold CubeBefore; intros; lia. Qed.
Lemma gate_cover__scene_step : forall hs m n i j z px py,
  0 <= i < m -> 0 <= j < n ->
  0 <= z < Znth j (Znth i hs []) 0 ->
  ((0 <=? px-(2*(m-1-i)+4*j)) && (px-(2*(m-1-i)+4*j) <? 7) &&
   (0 <=? py-(2*(m-1-i)+3*z)) && (py-(2*(m-1-i)+3*z) <? 6) &&
   (7*(py-(2*(m-1-i)+3*z))+(px-(2*(m-1-i)+4*j)) <? 42) &&
   negb (CubePixel (py-(2*(m-1-i)+3*z)) (px-(2*(m-1-i)+4*j)) =? 0) = true
   <-> CubeCovers hs m n i j z px py).
Proof.
  intros. unfold CubeCovers.
  repeat rewrite Bool.andb_true_iff.
  rewrite Bool.negb_true_iff, Z.eqb_neq.
  repeat rewrite Z.leb_le. repeat rewrite Z.ltb_lt.
  intuition lia.
Qed.
Lemma scene_overlay_step__scene_step : forall hs old out m n i j z,
  0 <= i < m -> 0 <= j < n ->
  0 <= z < Znth j (Znth i hs []) 0 ->
  SceneCanvas hs old m n i j z ->
  SpriteOverlay old out (4*n+2*m+1) (2*(m-1-i)+4*j) (2*(m-1-i)+3*z) 42 ->
  SceneCanvas hs out m n i j (z+1).
Proof.
  intros hs old out m n i j z Hi Hj Hz Hscene Hover q Hq.
  specialize (Hscene q Hq). specialize (Hover q Hq). cbn zeta in Hover.
  rewrite Hover. clear Hover.
  destruct ((0 <=? q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) &&
    (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j) <? 7) &&
    (0 <=? q/(4*n+2*m+1)-(2*(m-1-i)+3*z)) &&
    (q/(4*n+2*m+1)-(2*(m-1-i)+3*z) <? 6) &&
    (7*(q/(4*n+2*m+1)-(2*(m-1-i)+3*z))+
      (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) <? 42) &&
    negb (CubePixel (q/(4*n+2*m+1)-(2*(m-1-i)+3*z))
      (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) =? 0)) eqn:Hgate.
  - apply (gate_cover__scene_step hs m n i j z _ _ Hi Hj Hz) in Hgate.
    right. exists i,j,z. split.
    + unfold CubeBefore; lia.
    + split; [exact Hgate|]. split; [reflexivity|].
      intros ii jj zz Hbefore Hcovers. unfold CubeBefore in *; lia.
  - assert (Hnot : ~ CubeCovers hs m n i j z
      (q mod (4*n+2*m+1)) (q/(4*n+2*m+1))).
    { intro Hc. apply (gate_cover__scene_step hs m n i j z _ _ Hi Hj Hz) in Hc.
      congruence. }
    destruct Hscene as [[Hv Hnone]|[ii [jj [zz [Hb [Hc [Hv Hmax]]]]]]].
    + left. split; [exact Hv|]. intros a b c Hnew.
      apply prefix_step__scene_step in Hnew.
      destruct Hnew as [Hprev|[-> [-> ->]]]; [eapply Hnone; eauto|exact Hnot].
    + right. exists ii,jj,zz. split.
      * apply prefix_step__scene_step. auto.
      * split; [exact Hc|]. split; [exact Hv|].
        intros a b c Hnew Hcover.
        apply prefix_step__scene_step in Hnew.
        destruct Hnew as [Hprev|[-> [-> ->]]].
        -- eapply Hmax; eauto.
        -- contradiction.
Qed.
Lemma height_extend__height_updates : forall hs m n i j h,
  0 < n -> 0 <= i -> 0 <= j < n ->
  SceneHeight hs m n (i*n+j) h ->
  SceneHeight hs m n (i*n+j+1)
    (Z.max h (3*Znth j (Znth i hs []) 0 + 2*(m-1-i)+3)).
Proof.
  intros hs m n i j h Hn Hi Hj Hheight.
  assert (Hd : (i*n+j)/n=i).
  { rewrite Z.div_add_l by lia. rewrite Z.div_small by lia. lia. }
  assert (Hr : (i*n+j) mod n=j).
  { replace (i*n+j) with (j+i*n) by ring.
    rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity. }
  unfold SceneHeight in *.
  set (f := fun q => 3*Znth (q mod n) (Znth (q/n) hs []) 0 + 2*(m-1-q/n)+3) in *.
  assert (Hlast : f (i*n+j)=3*Znth j (Znth i hs []) 0 + 2*(m-1-i)+3).
  { unfold f. rewrite Hd, Hr. reflexivity. }
  rewrite <- Hlast.
  unfold max_value_of_subset_with_default, max_value_of_subset,
    max_object_of_subset in *.
  assert (Hu : forall q, 0 <= q < i*n+j -> f q <= h).
  { destruct Hheight as [[[a [[Ha Hb] He]] H0]|[Hb He]];
      intros q Hq; [specialize (Hb q Hq)|specialize (Hb q Hq)]; lia. }
  assert (H0 : 0 <= h).
  { destruct Hheight as [[_ H0]|[_ He]]; lia. }
  destruct (Z_le_gt_dec h (f (i*n+j))) as [Hle|Hgt].
  - rewrite Z.max_r by lia. left. split.
    + exists (i*n+j). split.
      * split.
        -- change (0 <= i*n+j < i*n+j+1). nia.
        -- intros q Hq. change (0 <= q < i*n+j+1) in Hq.
           destruct (Z.eq_dec q (i*n+j)); subst; try lia.
           specialize (Hu q ltac:(lia)). lia.
      * reflexivity.
    + lia.
  - rewrite Z.max_l by lia.
    destruct Hheight as [[[a [[Ha Hb] He]] Hnon]|[Hb He]].
    + left. split; [|assumption]. exists a. split; [split|assumption].
      * change (0 <= a < i*n+j+1).
        change (0 <= a < i*n+j) in Ha. lia.
      * intros q Hq. change (0 <= q < i*n+j+1) in Hq.
        destruct (Z.eq_dec q (i*n+j)); subst; try lia.
        specialize (Hu q ltac:(lia)). lia.
    + right. split; [|assumption]. intros q Hq.
      change (0 <= q < i*n+j+1) in Hq.
      destruct (Z.eq_dec q (i*n+j)); subst; try lia.
      apply Hb. change (0 <= q < i*n+j). lia.
Qed.
Lemma overlay_write__sprite_updates : forall old cur w ox oy dx dy v,
  7 <= w -> w <= 301 -> 0 <= ox -> ox+6 < w ->
  0 <= oy -> oy+5 < 401 -> 0 <= dx < 7 -> 0 <= dy < 6 ->
  Zlength cur = 120701 -> v <> 0 -> v = CubePixel dy dx ->
  SpriteOverlay old cur w ox oy (7*dy+dx) ->
  SpriteOverlay old (replace_Znth ((oy+dy)*w+ox+dx) v cur)
    w ox oy (7*dy+(dx+1)).
Proof.
  intros old cur w ox oy dx dy v Hw Hwmax Hox Hoxmax Hoy Hoymax Hdx Hdy Hlen Hv Heq Hover.
  assert (Hi : 0 <= (oy+dy)*w+ox+dx < Zlength cur) by (rewrite Hlen; nia).
  unfold SpriteOverlay in *; intros q Hq.
  specialize (Hover q Hq).
  destruct (Z.eq_dec q ((oy+dy)*w+ox+dx)) as [Hqi|Hqi].
  - subst q.
    rewrite Znth_replace_Znth_Same by exact Hi.
    assert (Hd : ((oy+dy)*w+ox+dx)/w = oy+dy).
    { symmetry; apply Z.div_unique with (r:=ox+dx); [left; lia|ring]. }
    assert (Hm : ((oy+dy)*w+ox+dx) mod w = ox+dx).
    { symmetry; apply Z.mod_unique with (q:=oy+dy); [left; lia|ring]. }
    rewrite Hd, Hm.
    replace (ox+dx-ox) with dx by ring.
    replace (oy+dy-oy) with dy by ring.
    assert (Hg : (0 <=? dx) && (dx <? 7) && (0 <=? dy) && (dy <? 6) &&
      (7*dy+dx <? 7*dy+(dx+1)) && negb (CubePixel dy dx =? 0) = true).
    { repeat rewrite andb_true_iff. repeat split; try apply Z.leb_le; try apply Z.ltb_lt;
      try (apply negb_true_iff; apply Z.eqb_neq); lia. }
    rewrite Hg. exact Heq.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
    rewrite Hover.
    set (a := q mod w - ox) in *.
    set (b := q / w - oy) in *.
    destruct ((0 <=? a) && (a <? 7) && (0 <=? b) && (b <? 6)) eqn:HB; rewrite ?andb_true_l, ?andb_false_l; [|reflexivity].
    destruct (negb (CubePixel b a =? 0)) eqn:HN; [|repeat rewrite andb_false_r; reflexivity].
    repeat rewrite andb_true_r.
    destruct (7*b+a <? 7*dy+dx) eqn:HL;
      destruct (7*b+a <? 7*dy+(dx+1)) eqn:HR; try reflexivity.
    + apply Z.ltb_lt in HL. apply Z.ltb_ge in HR. lia.
    + apply Z.ltb_ge in HL. apply Z.ltb_lt in HR.
      repeat rewrite andb_true_iff in HB.
      destruct HB as [[[Ha0 Ha7] Hb0] Hb6].
      apply Z.leb_le in Ha0. apply Z.ltb_lt in Ha7.
      apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb6.
      assert (Ha : a = dx) by lia. assert (Hb : b = dy) by lia.
      pose proof (Z.div_mod q w ltac:(lia)) as Hdiv.
      unfold a, b in Ha, Hb. exfalso; apply Hqi. nia.
Qed.
Lemma overlay_skip__sprite_updates : forall old cur w ox oy dx dy,
  0 <= dx < 7 -> 0 <= dy < 6 -> CubePixel dy dx = 0 ->
  SpriteOverlay old cur w ox oy (7*dy+dx) ->
  SpriteOverlay old cur w ox oy (7*dy+(dx+1)).
Proof.
  intros old cur w ox oy dx dy Hdx Hdy Hp Hover.
  unfold SpriteOverlay in *; intros q Hq.
  rewrite (Hover q Hq).
  set (a := q mod w - ox). set (b := q / w - oy).
  destruct ((0 <=? a) && (a <? 7) && (0 <=? b) && (b <? 6)) eqn:HB; rewrite ?andb_true_l, ?andb_false_l; [|reflexivity].
  destruct (negb (CubePixel b a =? 0)) eqn:HN; [|repeat rewrite andb_false_r; reflexivity].
  repeat rewrite andb_true_r.
  destruct (7*b+a <? 7*dy+dx) eqn:HL;
    destruct (7*b+a <? 7*dy+(dx+1)) eqn:HR; try reflexivity.
  - apply Z.ltb_lt in HL. apply Z.ltb_ge in HR. lia.
  - apply Z.ltb_ge in HL. apply Z.ltb_lt in HR.
    repeat rewrite andb_true_iff in HB.
    destruct HB as [[[Ha0 Ha7] Hb0] Hb6].
    apply Z.leb_le in Ha0. apply Z.ltb_lt in Ha7.
    apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb6.
    assert (Ha : a = dx) by lia. assert (Hb : b = dy) by lia.
    rewrite Ha, Hb, Hp, Z.eqb_refl in HN. discriminate.
Qed.
Lemma scene_pixel_transport__scene_exits : forall hs m n a b c aa bb cc px py v,
  (forall i j z, CubeCovers hs m n i j z px py ->
    (CubeBefore i j z a b c <-> CubeBefore i j z aa bb cc)) ->
  ScenePixel hs m n a b c px py v -> ScenePixel hs m n aa bb cc px py v.
Proof.
  intros hs m n a b c aa bb cc px py v HE HP.
  unfold ScenePixel in *.
  destruct HP as [[HV HB] | [i [j [z [HB [HC [HV HF]]]]]]].
  - left; split; auto. intros i j z HB' HC.
    apply (HB i j z); [apply (proj2 (HE i j z HC)); exact HB' | exact HC].
  - right; exists i, j, z; split.
    + apply (proj1 (HE i j z HC)); exact HB.
    + split; [exact HC|]. split; [exact HV|].
      intros ii jj zz HB' HC'. apply (HF ii jj zz); auto.
      apply (proj2 (HE ii jj zz HC')); exact HB'.
Qed.
Lemma scene_column_exit__scene_exits : forall hs out m n i j z,
  z = Znth j (Znth i hs []) 0 ->
  SceneCanvas hs out m n i j z -> SceneCanvas hs out m n i (j+1) 0.
Proof.
  intros hs out m n i j z HZ HS q HQ.
  eapply scene_pixel_transport__scene_exits; [|apply HS; exact HQ].
  intros ii jj zz HC.
  unfold CubeCovers in HC; destruct HC as [HI [HJ [HZ' HC]]].
  unfold CubeBefore. destruct (Z.eq_dec ii i); subst; try lia.
  destruct (Z.eq_dec jj j); subst; try lia.
Qed.
Lemma scene_row_exit__scene_exits : forall hs out m n i,
  SceneCanvas hs out m n i n 0 -> SceneCanvas hs out m n (i+1) 0 0.
Proof.
  intros hs out m n i HS q HQ.
  eapply scene_pixel_transport__scene_exits; [|apply HS; exact HQ].
  intros ii jj zz HC.
  unfold CubeCovers in HC; destruct HC as [HI [HJ [HZ HC]]].
  unfold CubeBefore. lia.
Qed.
Lemma height_positive__height_exits :
  forall hs m n h,
  1 <= m -> 1 <= n ->
  (forall r c, ((0 <= r /\ r < m) /\ 0 <= c) /\ c < n ->
     1 <= Znth c (Znth r hs []) 0 /\ Znth c (Znth r hs []) 0 <= 100) ->
  SceneHeight hs m n (m*n) h -> 1 <= h.
Proof.
  intros hs m n h Hm Hn Hcells Hscene.
  pose proof (Hcells 0 0 ltac:(lia)) as Hcell.
  assert (Hq : 0 <= 0 < m*n) by nia.
  unfold SceneHeight, max_value_of_subset_with_default,
    max_value_of_subset, max_object_of_subset in Hscene.
  destruct Hscene as [[[a [[Ha Hu] He]] Hnonneg] | [Hu He]].
  - specialize (Hu 0 Hq).
    rewrite He in Hu.
    rewrite Z.mod_0_l, Z.div_0_l in Hu by lia.
    nia.
  - specialize (Hu 0 Hq).
    rewrite Z.mod_0_l, Z.div_0_l in Hu by lia.
    nia.
Qed.
Lemma reassoc13__render_safety (T : Type) (op : T -> T -> T) (R : T -> T -> Prop)
    (step : forall a b c, R (op a (op b c)) (op (op a b) c))
    (chain : forall a b c, R a b -> R b c -> R a c)
    (A B C D E F G H I J K L M Q : T) :
  R (op (op (op (op (op (op (op (op (op (op (op (op A B) C) D) E) F) G) H) I) J) K) L) M) Q ->
  R (op A (op B (op C (op D (op E (op F (op G (op H (op I (op J (op K (op L M)))))))))))) Q.
Proof.
  intros HX.
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  eapply chain; [apply step |].
  exact HX.
Qed.

Lemma overlay_write_sized__reuse_core : forall old cur cap w ox oy dx dy v,
  0 < w -> 0 <= ox -> ox+6 < w ->
  0 <= dx < 7 -> 0 <= dy < 6 ->
  Zlength cur = cap -> 0 <= (oy+dy)*w+ox+dx < cap ->
  v <> 0 -> v = CubePixel dy dx ->
  SpriteOverlaySized old cur cap w ox oy (7*dy+dx) ->
  SpriteOverlaySized old (replace_Znth ((oy+dy)*w+ox+dx) v cur)
    cap w ox oy (7*dy+(dx+1)).
Proof.
  intros old cur cap w ox oy dx dy v Hw Hox Hoxmax Hdx Hdy Hlen Hindex Hv Heq Hover.
  assert (Hi : 0 <= (oy+dy)*w+ox+dx < Zlength cur) by (rewrite Hlen; nia).
  unfold SpriteOverlaySized in *; intros q Hq.
  specialize (Hover q Hq).
  destruct (Z.eq_dec q ((oy+dy)*w+ox+dx)) as [Hqi|Hqi].
  - subst q.
    rewrite Znth_replace_Znth_Same by exact Hi.
    assert (Hd : ((oy+dy)*w+ox+dx)/w = oy+dy).
    { symmetry; apply Z.div_unique with (r:=ox+dx); [left; lia|ring]. }
    assert (Hm : ((oy+dy)*w+ox+dx) mod w = ox+dx).
    { symmetry; apply Z.mod_unique with (q:=oy+dy); [left; lia|ring]. }
    rewrite Hd, Hm.
    replace (ox+dx-ox) with dx by ring.
    replace (oy+dy-oy) with dy by ring.
    assert (Hg : (0 <=? dx) && (dx <? 7) && (0 <=? dy) && (dy <? 6) &&
      (7*dy+dx <? 7*dy+(dx+1)) && negb (CubePixel dy dx =? 0) = true).
    { repeat rewrite andb_true_iff. repeat split; try apply Z.leb_le; try apply Z.ltb_lt;
      try (apply negb_true_iff; apply Z.eqb_neq); lia. }
    rewrite Hg. exact Heq.
  - rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
    rewrite Hover.
    set (a := q mod w - ox) in *.
    set (b := q / w - oy) in *.
    destruct ((0 <=? a) && (a <? 7) && (0 <=? b) && (b <? 6)) eqn:HB; rewrite ?andb_true_l, ?andb_false_l; [|reflexivity].
    destruct (negb (CubePixel b a =? 0)) eqn:HN; [|repeat rewrite andb_false_r; reflexivity].
    repeat rewrite andb_true_r.
    destruct (7*b+a <? 7*dy+dx) eqn:HL;
      destruct (7*b+a <? 7*dy+(dx+1)) eqn:HR; try reflexivity.
    + apply Z.ltb_lt in HL. apply Z.ltb_ge in HR. lia.
    + apply Z.ltb_ge in HL. apply Z.ltb_lt in HR.
      repeat rewrite andb_true_iff in HB.
      destruct HB as [[[Ha0 Ha7] Hb0] Hb6].
      apply Z.leb_le in Ha0. apply Z.ltb_lt in Ha7.
      apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb6.
      assert (Ha : a = dx) by lia. assert (Hb : b = dy) by lia.
      pose proof (Z.div_mod q w ltac:(lia)) as Hdiv.
      unfold a, b in Ha, Hb. exfalso; apply Hqi. nia.
Qed.
Lemma overlay_skip_sized__reuse_core : forall old cur cap w ox oy dx dy,
  0 <= dx < 7 -> 0 <= dy < 6 -> CubePixel dy dx = 0 ->
  SpriteOverlaySized old cur cap w ox oy (7*dy+dx) ->
  SpriteOverlaySized old cur cap w ox oy (7*dy+(dx+1)).
Proof.
  intros old cur cap w ox oy dx dy Hdx Hdy Hp Hover.
  unfold SpriteOverlaySized in *; intros q Hq.
  rewrite (Hover q Hq).
  set (a := q mod w - ox). set (b := q / w - oy).
  destruct ((0 <=? a) && (a <? 7) && (0 <=? b) && (b <? 6)) eqn:HB; rewrite ?andb_true_l, ?andb_false_l; [|reflexivity].
  destruct (negb (CubePixel b a =? 0)) eqn:HN; [|repeat rewrite andb_false_r; reflexivity].
  repeat rewrite andb_true_r.
  destruct (7*b+a <? 7*dy+dx) eqn:HL;
    destruct (7*b+a <? 7*dy+(dx+1)) eqn:HR; try reflexivity.
  - apply Z.ltb_lt in HL. apply Z.ltb_ge in HR. lia.
  - apply Z.ltb_ge in HL. apply Z.ltb_lt in HR.
    repeat rewrite andb_true_iff in HB.
    destruct HB as [[[Ha0 Ha7] Hb0] Hb6].
    apply Z.leb_le in Ha0. apply Z.ltb_lt in Ha7.
    apply Z.leb_le in Hb0. apply Z.ltb_lt in Hb6.
    assert (Ha : a = dx) by lia. assert (Hb : b = dy) by lia.
    rewrite Ha, Hb, Hp, Z.eqb_refl in HN. discriminate.
Qed.
Lemma scene_height_empty__reuse_core : forall hs m n,
  SceneHeight hs m n (0*n) 0.
Proof.
  intros hs m n.
  unfold SceneHeight, max_value_of_subset_with_default.
  right. split.
  - intros q Hq. change (0 <= q < 0*n) in Hq. lia.
  - reflexivity.
Qed.
Lemma scene_overlay_step_sized__reuse_core : forall hs old out cap m n i j z,
  0 <= i < m -> 0 <= j < n ->
  0 <= z < Znth j (Znth i hs []) 0 ->
  SceneCanvasSized hs old cap m n i j z ->
  SpriteOverlaySized old out cap (4*n+2*m+1) (2*(m-1-i)+4*j) (2*(m-1-i)+3*z) 42 ->
  SceneCanvasSized hs out cap m n i j (z+1).
Proof.
  intros hs old out cap m n i j z Hi Hj Hz Hscene Hover q Hq.
  specialize (Hscene q Hq). specialize (Hover q Hq). cbn zeta in Hover.
  rewrite Hover. clear Hover.
  destruct ((0 <=? q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) &&
    (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j) <? 7) &&
    (0 <=? q/(4*n+2*m+1)-(2*(m-1-i)+3*z)) &&
    (q/(4*n+2*m+1)-(2*(m-1-i)+3*z) <? 6) &&
    (7*(q/(4*n+2*m+1)-(2*(m-1-i)+3*z))+
      (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) <? 42) &&
    negb (CubePixel (q/(4*n+2*m+1)-(2*(m-1-i)+3*z))
      (q mod (4*n+2*m+1)-(2*(m-1-i)+4*j)) =? 0)) eqn:Hgate.
  - apply (gate_cover__scene_step hs m n i j z _ _ Hi Hj Hz) in Hgate.
    right. exists i,j,z. split.
    + unfold CubeBefore; lia.
    + split; [exact Hgate|]. split; [reflexivity|].
      intros ii jj zz Hbefore Hcovers. unfold CubeBefore in *; lia.
  - assert (Hnot : ~ CubeCovers hs m n i j z
      (q mod (4*n+2*m+1)) (q/(4*n+2*m+1))).
    { intro Hc. apply (gate_cover__scene_step hs m n i j z _ _ Hi Hj Hz) in Hc.
      congruence. }
    destruct Hscene as [[Hv Hnone]|[ii [jj [zz [Hb [Hc [Hv Hmax]]]]]]].
    + left. split; [exact Hv|]. intros a b c Hnew.
      apply prefix_step__scene_step in Hnew.
      destruct Hnew as [Hprev|[-> [-> ->]]]; [eapply Hnone; eauto|exact Hnot].
    + right. exists ii,jj,zz. split.
      * apply prefix_step__scene_step. auto.
      * split; [exact Hc|]. split; [exact Hv|].
        intros a b c Hnew Hcover.
        apply prefix_step__scene_step in Hnew.
        destruct Hnew as [Hprev|[-> [-> ->]]].
        -- eapply Hmax; eauto.
        -- contradiction.
Qed.
Lemma scene_column_exit_sized__reuse_core : forall hs out cap m n i j z,
  z = Znth j (Znth i hs []) 0 ->
  SceneCanvasSized hs out cap m n i j z ->
  SceneCanvasSized hs out cap m n i (j+1) 0.
Proof.
  intros hs out cap m n i j z HZ HS q HQ.
  eapply scene_pixel_transport__scene_exits; [|apply HS; exact HQ].
  intros ii jj zz HC.
  unfold CubeCovers in HC; destruct HC as [HI [HJ [HZ' HC]]].
  unfold CubeBefore. destruct (Z.eq_dec ii i); subst; try lia.
  destruct (Z.eq_dec jj j); subst; try lia.
Qed.
Lemma scene_row_exit_sized__reuse_core : forall hs out cap m n i,
  SceneCanvasSized hs out cap m n i n 0 ->
  SceneCanvasSized hs out cap m n (i+1) 0 0.
Proof.
  intros hs out cap m n i HS q HQ.
  eapply scene_pixel_transport__scene_exits; [|apply HS; exact HQ].
  intros ii jj zz HC.
  unfold CubeCovers in HC; destruct HC as [HI [HJ [HZ HC]]].
  unfold CubeBefore. lia.
Qed.
Lemma scene_rectangle_sized__final_result : forall hs out m n h,
  1 <= m -> 1 <= n -> 1 <= h ->
  (forall i j, 0 <= i < m -> 0 <= j < n ->
    1 <= Znth j (Znth i hs []) 0 <= 100) ->
  SceneHeight hs m n (m*n) h -> SceneCanvasSized hs out ((4*n+2*m+1)*h) m n m 0 0 ->
  StereogramSized hs out m n h.
Proof.
  intros hs out m n h Hm Hn Hh Hhs Hheight Hcanvas.
  destruct (scene_height_extrema__final_scene hs m n h Hm Hn Hhs Hheight)
    as [Hall [a [b [Ha [Hb Htop]]]]].
  assert (Hub : forall i j, 0 <= i < m -> 0 <= j < n ->
    Znth j (Znth i hs []) 0 <= 100) by (intros; apply Hhs; auto).
  unfold StereogramSized. split; [exact Hcanvas|]. split; [exact Hh|]. split.
  - intros px py v Hscene Hnon.
    destruct Hscene as [[Heq _]|[i [j [z [_ [Hc [Heq Hfront]]]]]]]; [contradiction|].
    destruct Hc as [Hi [Hj [Hz [Hx [Hy Hpixel]]]]].
    pose proof (Hall i j Hi Hj). split; nia.
  - split.
    + assert (Hc : CubeCovers hs m n a b
        (Znth b (Znth a hs []) 0-1) (2*(m-1-a)+4*b+2) (h-1)).
      { pose proof (Hhs a b Ha Hb).
        unfold CubeCovers. repeat split; try lia.
        replace (h-1-(2*(m-1-a)+3*(Znth b (Znth a hs []) 0-1))) with 5 by lia.
        replace (2*(m-1-a)+4*b+2-(2*(m-1-a)+4*b)) with 2 by ring.
        vm_compute. discriminate. }
      destruct (scene_cover_visible__final_scene hs m n
        (2*(m-1-a)+4*b+2) (h-1) Hm Hn Hub
        ltac:(exists a,b,(Znth b (Znth a hs []) 0-1); exact Hc)) as [v Hv].
      exists (2*(m-1-a)+4*b+2),v. exact Hv.
    + assert (Hc : CubeCovers hs m n 0 (n-1) 0 (4*n+2*m) (2*m)).
      { pose proof (Hhs 0 (n-1) ltac:(lia) ltac:(lia)).
        unfold CubeCovers. repeat split; try lia.
        replace (2*m-(2*(m-1-0)+3*0)) with 2 by ring.
        replace (4*n+2*m-(2*(m-1-0)+4*(n-1))) with 6 by ring.
        vm_compute. discriminate. }
      destruct (scene_cover_visible__final_scene hs m n (4*n+2*m) (2*m)
        Hm Hn Hub ltac:(exists 0,(n-1),0; exact Hc)) as [v Hv].
      exists (2*m),v. exact Hv.
Qed.
