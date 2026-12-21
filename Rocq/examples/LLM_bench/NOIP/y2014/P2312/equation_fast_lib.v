From Stdlib Require Export ZArith List Znumtheory.
Require Export SimpleC.EE.LLM_bench.NOIP.y2014.P2312.equation_revision_lib.
Import ListNotations.
Local Open Scope Z_scope.

(** The actual judge includes the upper endpoint m=1000000. *)
Definition EquationFastPre (cs : list Z) (n m : Z) : Prop :=
  1 <= n <= 100 /\ 1 <= m <= 1000000 /\ Zlength cs = n+1 /\
  Forall (fun a => Z.abs a <= 10^10000) cs /\ Znth n cs 0 <> 0.

(** The written coefficient prefix holds the actual signed residues. *)
Definition EquationResidues (cs : list Z) (p upto : Z) (rs : list Z) : Prop :=
  forall i, 0 <= i < upto ->
    0 <= Znth i rs 0 < p /\ Znth i rs 0 = Znth i cs 0 mod p.

(** Complete increasing modular roots in the stated prefix of residue space. *)
Definition EquationClasses (cs : list Z) (p upto : Z) (classes : list Z) : Prop :=
  mono_inc classes /\
  forall r, In r classes <->
    0 <= r < upto /\ EquationPolynomial cs r mod p = 0.

(** Exact roots in completed blocks and the visited prefix of this block.
    This is a set of mathematical inputs, not an execution-history predicate. *)
Definition EquationBlockRoots (cs : list Z) (m base : Z)
    (classes : list Z) (j : Z) (out : list Z) : Prop :=
  mono_inc out /\
  forall x, In x out <->
    1 <= x <= m /\ EquationPolynomial cs x = 0 /\
    (x < base \/ exists k, 0 <= k < j /\ x = base + Znth k classes 0).

From Stdlib Require Import Lia Psatz.
From Stdlib Require Import Lia Psatz Bool Sorting.Sorted.
Require Import Stdlib.micromega.Psatz.
From Stdlib Require Import Lia.
From Stdlib Require Import Lia Ring.
From Stdlib Require Import Lia Psatz Wf_nat.
Lemma power_mod_congruent__final_result : forall x y p n,
  0 < p -> 0 <= n -> x mod p = y mod p ->
  x^n mod p = y^n mod p.
Proof.
  intros x y p n Hp Hn He.
  replace n with (Z.of_nat (Z.to_nat n)) by lia.
  induction (Z.to_nat n) as [|k IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    rewrite (Z.mul_mod x (x ^ Z.of_nat k) p),
      (Z.mul_mod y (y ^ Z.of_nat k) p) by lia.
    rewrite He, IH. reflexivity.
Qed.
Lemma add_mod_congruent__final_result : forall a b c d p,
  0 < p -> a mod p = c mod p -> b mod p = d mod p ->
  (a+b) mod p = (c+d) mod p.
Proof.
  intros a b c d p Hp Ha Hb.
  rewrite (Z.add_mod a b p), (Z.add_mod c d p) by lia.
  rewrite Ha,Hb. reflexivity.
Qed.
Lemma mul_mod_congruent__final_result : forall a b c d p,
  0 < p -> a mod p = c mod p -> b mod p = d mod p ->
  (a*b) mod p = (c*d) mod p.
Proof.
  intros a b c d p Hp Ha Hb.
  rewrite (Z.mul_mod a b p), (Z.mul_mod c d p) by lia.
  rewrite Ha,Hb. reflexivity.
Qed.
Lemma prefix_mod_congruent__final_result : forall cs x y p k,
  0 < p -> x mod p = y mod p ->
  Sum.sum (fun i : Z => 0 <= i < Z.of_nat k)
    (fun i => Znth i cs 0 * x^i) mod p =
  Sum.sum (fun i : Z => 0 <= i < Z.of_nat k)
    (fun i => Znth i cs 0 * y^i) mod p.
Proof.
  intros cs x y p k Hp He. induction k as [|k IH].
  - rewrite !sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) by lia.
    rewrite !sum_Z_range_extend_right by lia.
    apply add_mod_congruent__final_result; [exact Hp|exact IH|].
    apply mul_mod_congruent__final_result; [exact Hp|reflexivity|].
    apply power_mod_congruent__final_result; try lia; exact He.
Qed.
Lemma polynomial_mod_periodic__final_result : forall cs x y p,
  0 < p -> x mod p = y mod p ->
  EquationPolynomial cs x mod p = EquationPolynomial cs y mod p.
Proof.
  intros cs x y p Hp He. unfold EquationPolynomial.
  rewrite (Zlength_correct cs).
  apply prefix_mod_congruent__final_result; assumption.
Qed.
Lemma no_classes_no_roots__final_result : forall cs m small,
  0 < small -> EquationClasses cs small (Z.min m (small-1)+1) [] ->
  forall x, 1 <= x <= m -> EquationPolynomial cs x <> 0.
Proof.
  intros cs m small Hp [Hi Hclasses] x Hx Hz.
  assert (Hr := Z.mod_pos_bound x small Hp).
  assert (Hxm : x mod small <= x).
  { pose proof (Z.mod_le x small ltac:(lia) Hp). lia. }
  assert (Hrange : 0 <= x mod small < Z.min m (small-1)+1).
  { pose proof (Z.min_glb m (small-1) (x mod small) ltac:(lia) ltac:(lia)). lia. }
  assert (Hin : In (x mod small) []).
  { apply Hclasses. split; [exact Hrange|].
    rewrite <- (polynomial_mod_periodic__final_result cs x (x mod small) small Hp).
    - rewrite Hz, Z.mod_0_l by lia. reflexivity.
    - rewrite Z.mod_mod by lia. reflexivity. }
  exact Hin.
Qed.
Lemma completed_spec__final_result : forall cs m base classes out count,
  Zlength out = count -> base > m ->
  EquationBlockRoots cs m base classes 0 out -> EquationSpec cs m count out.
Proof.
  intros cs m base classes out count Hl Hb [Hi Hroots].
  split; [exact Hl|]. split; [exact Hi|]. intro x. rewrite Hroots.
  split; [tauto|]. intros [Hx Hr]. split; [exact Hx|]. split; [exact Hr|]. left. lia.
Qed.
Lemma empty_spec__final_result : forall cs m base small out count,
  Zlength out = count -> 0 < small ->
  EquationClasses cs small (Z.min m (small-1)+1) [] ->
  EquationBlockRoots cs m base [] 0 out -> EquationSpec cs m count out.
Proof.
  intros cs m base small out count Hl Hp Hc [Hi Hroots].
  split; [exact Hl|]. split; [exact Hi|]. intro x. rewrite Hroots.
  pose proof (no_classes_no_roots__final_result cs m small Hp Hc x).
  split; [tauto|]. intros [Hx Hr]. exfalso. apply H; assumption.
Qed.
Lemma block_result__final_result : forall cs m base small classes out count,
 Zlength out = m -> 0 <= count <= m -> 0 < small ->
 EquationClasses cs small (Z.min m (small-1)+1) classes ->
 EquationBlockRoots cs m base classes 0 (sublist 0 count out) ->
 (base > m \/ classes = []) ->
 EquationSpec cs m count (sublist 0 count out).
Proof.
 intros cs m base small classes out count Hlen Hcount Hp Hclasses Hblock Hend.
 assert (Hl : Zlength (sublist 0 count out) = count).
 { rewrite Zlength_correct, sublist_length by lia.
   rewrite Z2Nat.id by lia. lia. }
 destruct Hend as [Hdone|Hempty].
 - eapply completed_spec__final_result; eauto.
 - subst classes. eapply empty_spec__final_result; eauto.
Qed.
Lemma checker_sound__prime_witness : forall p,
  1 < p <= 1022531 ->
  forallb (fun d => negb (Z.eqb (p mod Z.of_nat d) 0)) (seq 2 1022) = true ->
  prime p.
Proof.
  intros p Hp Hcheck.
  assert (Hsmall : forall d, 2 <= d <= 1023 -> ~ (d | p)).
  { intros d Hd Hdiv.
    assert (Hin : In (Z.to_nat d) (seq 2 1022)).
    { apply in_seq. split; apply Nat2Z.inj_le; rewrite ?Z2Nat.id by lia; simpl; lia. }
    apply forallb_forall with (x := Z.to_nat d) in Hcheck; auto.
    rewrite Z2Nat.id in Hcheck by lia.
    apply negb_true_iff in Hcheck. apply Z.eqb_neq in Hcheck.
    apply Hcheck. apply Zdivide_mod. exact Hdiv. }
  apply prime_alt. split; [lia|]. intros d Hd Hdiv.
  destruct (Z_le_gt_dec d 1023) as [Hlo|Hhi].
  - apply (Hsmall d); auto; lia.
  - destruct Hdiv as [k Hk].
    assert (Hkb : 2 <= k <= 1023) by nia.
    apply (Hsmall k Hkb). exists d. nia.
Qed.
Lemma sorted_checker__prime_witness : forall ps : list Z,
  forallb (fun xy => Z.ltb (fst xy) (snd xy)) (combine ps (tl ps)) = true ->
  StronglySorted Z.lt ps.
Proof.
  intros ps H. apply Sorted_StronglySorted; [intros a b c; lia|].
  induction ps as [|p ps IH]; [constructor|].
  destruct ps as [|q qs].
  - repeat constructor.
  - simpl in H. apply andb_true_iff in H. destruct H as [Hpq Htail].
    constructor.
    + apply IH. exact Htail.
    + constructor. now apply Z.ltb_lt.
Qed.
Lemma coprime_product__prime_witness : forall p ps,
  prime p -> Forall prime ps -> Forall (Z.lt p) ps ->
  rel_prime p (fold_right Z.mul 1 ps).
Proof.
  intros p ps Hp Hps Hlt. induction ps as [|q qs IH].
  - simpl. apply rel_prime_sym, rel_prime_1.
  - inversion Hps as [|? ? Hq Hqs]; inversion Hlt as [|? ? Hpq Hltqs]; subst. simpl.
    apply rel_prime_mult.
    + apply prime_rel_prime; auto.
      intro Hdiv. pose proof (prime_div_prime p q Hp Hq Hdiv). lia.
    + apply IH; assumption.
Qed.
Lemma product_divides__prime_witness : forall ps v,
  StronglySorted Z.lt ps -> Forall prime ps ->
  (forall p, In p ps -> (p | v)) -> (fold_right Z.mul 1 ps | v).
Proof.
  intros ps. induction ps as [|p ps IH]; intros v Hsort Hprime Hall.
  - simpl. apply Z.divide_1_l.
  - inversion Hsort as [|? ? Hsortps Hltps]; inversion Hprime as [|? ? Hp Hprimeps]; subst.
    assert (Htail : (fold_right Z.mul 1 ps | v)).
    { apply IH; auto. intros q Hq. apply Hall. right. exact Hq. }
    pose proof (coprime_product__prime_witness p ps Hp Hprimeps Hltps) as Hcop.
    destruct Htail as [k Hk].
    assert (Hpk : (p | k)).
    { eapply Gauss with (b := fold_right Z.mul 1 ps).
      - rewrite Z.mul_comm, <- Hk. apply Hall. left. reflexivity.
      - exact Hcop. }
    destruct Hpk as [r Hr]. exists r. simpl. nia.
Qed.
Lemma covered_checker_sound__prime_witness : forall ds p,
  1 < p <= 1022531 ->
  forallb (fun d => existsb (fun q => (1 <? q) &&
    (Z.of_nat d mod q =? 0)) ds) (seq 2 1022) = true ->
  forallb (fun q => negb (Z.eqb (p mod q) 0)) ds = true -> prime p.
Proof.
  intros ds p Hp Hcover Hcheck. apply checker_sound__prime_witness; auto.
  apply forallb_forall. intros d Hin.
  apply negb_true_iff, Z.eqb_neq. intro Hmod.
  apply forallb_forall with (x := d) in Hcover; auto.
  apply existsb_exists in Hcover. destruct Hcover as [q [Hq Hdiv]].
  apply andb_true_iff in Hdiv. destruct Hdiv as [Hpos Hdiv].
  apply Z.ltb_lt in Hpos. apply Z.eqb_eq in Hdiv.
  apply forallb_forall with (x := q) in Hcheck; auto.
  apply negb_true_iff, Z.eqb_neq in Hcheck. apply Hcheck, Zdivide_mod.
  apply Z.divide_trans with (Z.of_nat d).
  - apply Zmod_divide; auto; lia.
  - apply Zmod_divide; auto. apply in_seq in Hin. lia.
Qed.
Lemma product_lower__prime_witness : forall ps b,
  0 <= b -> Forall (fun p => b <= p) ps ->
  b ^ Z.of_nat (length ps) <= fold_right Z.mul 1 ps.
Proof.
  intros ps b Hb Hps. induction ps as [|p ps IH].
  - simpl. lia.
  - inversion Hps as [|? ? Hp Htail]; subst. specialize (IH Htail).
    simpl length. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    simpl fold_right.
    pose proof (Z.pow_nonneg b (Z.of_nat (length ps)) Hb).
    nia.
Qed.
Lemma available_prime__prime_witness : forall v,
  0 < Z.abs v <= 10^10000 ->
  exists q, 1000003 <= q <= 1999999 /\ prime q /\ q mod 2 = 1 /\ v mod q <> 0.
Proof.
  intros v Hv.
  set (ps := [1000003; 1000033; 1000037; 1000039; 1000081; 1000099; 1000117; 1000121; 1000133; 1000151; 1000159; 1000171; 1000183; 1000187; 1000193; 1000199; 1000211; 1000213; 1000231; 1000249; 1000253; 1000273; 1000289; 1000291; 1000303; 1000313; 1000333; 1000357; 1000367; 1000381; 1000393; 1000397; 1000403; 1000409; 1000423; 1000427; 1000429; 1000453; 1000457; 1000507; 1000537; 1000541; 1000547; 1000577; 1000579; 1000589; 1000609; 1000619; 1000621; 1000639; 1000651; 1000667; 1000669; 1000679; 1000691; 1000697; 1000721; 1000723; 1000763; 1000777; 1000793; 1000829; 1000847; 1000849; 1000859; 1000861; 1000889; 1000907; 1000919; 1000921; 1000931; 1000969; 1000973; 1000981; 1000999; 1001003; 1001017; 1001023; 1001027; 1001041; 1001069; 1001081; 1001087; 1001089; 1001093; 1001107; 1001123; 1001153; 1001159; 1001173; 1001177; 1001191; 1001197; 1001219; 1001237; 1001267; 1001279; 1001291; 1001303; 1001311; 1001321; 1001323; 1001327; 1001347; 1001353; 1001369; 1001381; 1001387; 1001389; 1001401; 1001411; 1001431; 1001447; 1001459; 1001467; 1001491; 1001501; 1001527; 1001531; 1001549; 1001551; 1001563; 1001569; 1001587; 1001593; 1001621; 1001629; 1001639; 1001659; 1001669; 1001683; 1001687; 1001713; 1001723; 1001743; 1001783; 1001797; 1001801; 1001807; 1001809; 1001821; 1001831; 1001839; 1001911; 1001933; 1001941; 1001947; 1001953; 1001977; 1001981; 1001983; 1001989; 1002017; 1002049; 1002061; 1002073; 1002077; 1002083; 1002091; 1002101; 1002109; 1002121; 1002143; 1002149; 1002151; 1002173; 1002191; 1002227; 1002241; 1002247; 1002257; 1002259; 1002263; 1002289; 1002299; 1002341; 1002343; 1002347; 1002349; 1002359; 1002361; 1002377; 1002403; 1002427; 1002433; 1002451; 1002457; 1002467; 1002481; 1002487; 1002493; 1002503; 1002511; 1002517; 1002523; 1002527; 1002553; 1002569; 1002577; 1002583; 1002619; 1002623; 1002647; 1002653; 1002679; 1002709; 1002713; 1002719; 1002721; 1002739; 1002751; 1002767; 1002769; 1002773; 1002787; 1002797; 1002809; 1002817; 1002821; 1002851; 1002853; 1002857; 1002863; 1002871; 1002887; 1002893; 1002899; 1002913; 1002917; 1002929; 1002931; 1002973; 1002979; 1003001; 1003003; 1003019; 1003039; 1003049; 1003087; 1003091; 1003097; 1003103; 1003109; 1003111; 1003133; 1003141; 1003193; 1003199; 1003201; 1003241; 1003259; 1003273; 1003279; 1003291; 1003307; 1003337; 1003349; 1003351; 1003361; 1003363; 1003367; 1003369; 1003381; 1003397; 1003411; 1003417; 1003433; 1003463; 1003469; 1003507; 1003517; 1003543; 1003549; 1003589; 1003601; 1003609; 1003619; 1003621; 1003627; 1003631; 1003679; 1003693; 1003711; 1003729; 1003733; 1003741; 1003747; 1003753; 1003757; 1003763; 1003771; 1003787; 1003817; 1003819; 1003841; 1003879; 1003889; 1003897; 1003907; 1003909; 1003913; 1003931; 1003943; 1003957; 1003963; 1004027; 1004033; 1004053; 1004057; 1004063; 1004077; 1004089; 1004117; 1004119; 1004137; 1004141; 1004161; 1004167; 1004209; 1004221; 1004233; 1004273; 1004279; 1004287; 1004293; 1004303; 1004317; 1004323; 1004363; 1004371; 1004401; 1004429; 1004441; 1004449; 1004453; 1004461; 1004477; 1004483; 1004501; 1004527; 1004537; 1004551; 1004561; 1004567; 1004599; 1004651; 1004657; 1004659; 1004669; 1004671; 1004677; 1004687; 1004723; 1004737; 1004743; 1004747; 1004749; 1004761; 1004779; 1004797; 1004873; 1004903; 1004911; 1004917; 1004963; 1004977; 1004981; 1004987; 1005007; 1005013; 1005019; 1005029; 1005041; 1005049; 1005071; 1005073; 1005079; 1005101; 1005107; 1005131; 1005133; 1005143; 1005161; 1005187; 1005203; 1005209; 1005217; 1005223; 1005229; 1005239; 1005241; 1005269; 1005287; 1005293; 1005313; 1005317; 1005331; 1005349; 1005359; 1005371; 1005373; 1005391; 1005409; 1005413; 1005427; 1005437; 1005439; 1005457; 1005467; 1005481; 1005493; 1005503; 1005527; 1005541; 1005551; 1005553; 1005581; 1005593; 1005617; 1005619; 1005637; 1005643; 1005647; 1005661; 1005677; 1005679; 1005701; 1005709; 1005751; 1005761; 1005821; 1005827; 1005833; 1005883; 1005911; 1005913; 1005931; 1005937; 1005959; 1005971; 1005989; 1006003; 1006007; 1006021; 1006037; 1006063; 1006087; 1006091; 1006123; 1006133; 1006147; 1006151; 1006153; 1006163; 1006169; 1006171; 1006177; 1006189; 1006193; 1006217; 1006219; 1006231; 1006237; 1006241; 1006249; 1006253; 1006267; 1006279; 1006301; 1006303; 1006307; 1006309; 1006331; 1006333; 1006337; 1006339; 1006351; 1006361; 1006367; 1006391; 1006393; 1006433; 1006441; 1006463; 1006469; 1006471; 1006493; 1006507; 1006513; 1006531; 1006543; 1006547; 1006559; 1006583; 1006589; 1006609; 1006613; 1006633; 1006637; 1006651; 1006711; 1006721; 1006739; 1006751; 1006769; 1006781; 1006783; 1006799; 1006847; 1006853; 1006861; 1006877; 1006879; 1006883; 1006891; 1006897; 1006933; 1006937; 1006949; 1006969; 1006979; 1006987; 1006991; 1007021; 1007023; 1007047; 1007059; 1007081; 1007089; 1007099; 1007117; 1007119; 1007129; 1007137; 1007161; 1007173; 1007179; 1007203; 1007231; 1007243; 1007249; 1007297; 1007299; 1007309; 1007317; 1007339; 1007353; 1007359; 1007381; 1007387; 1007401; 1007417; 1007429; 1007441; 1007459; 1007467; 1007483; 1007497; 1007519; 1007527; 1007549; 1007557; 1007597; 1007599; 1007609; 1007647; 1007651; 1007681; 1007683; 1007693; 1007701; 1007711; 1007719; 1007723; 1007729; 1007731; 1007749; 1007753; 1007759; 1007767; 1007771; 1007789; 1007801; 1007807; 1007813; 1007819; 1007827; 1007857; 1007861; 1007873; 1007887; 1007891; 1007921; 1007933; 1007939; 1007957; 1007959; 1007971; 1007977; 1008001; 1008013; 1008017; 1008031; 1008037; 1008041; 1008043; 1008101; 1008131; 1008157; 1008181; 1008187; 1008193; 1008199; 1008209; 1008223; 1008229; 1008233; 1008239; 1008247; 1008257; 1008263; 1008317; 1008323; 1008331; 1008347; 1008353; 1008373; 1008379; 1008401; 1008407; 1008409; 1008419; 1008421; 1008433; 1008437; 1008451; 1008467; 1008493; 1008499; 1008503; 1008517; 1008541; 1008547; 1008563; 1008571; 1008587; 1008589; 1008607; 1008611; 1008613; 1008617; 1008659; 1008701; 1008719; 1008743; 1008773; 1008779; 1008781; 1008793; 1008809; 1008817; 1008829; 1008851; 1008853; 1008857; 1008859; 1008863; 1008871; 1008901; 1008911; 1008913; 1008923; 1008937; 1008947; 1008979; 1008983; 1008989; 1008991; 1009007; 1009037; 1009049; 1009061; 1009097; 1009121; 1009139; 1009153; 1009157; 1009159; 1009163; 1009189; 1009193; 1009199; 1009201; 1009207; 1009237; 1009243; 1009247; 1009259; 1009289; 1009291; 1009301; 1009303; 1009319; 1009321; 1009343; 1009357; 1009361; 1009369; 1009373; 1009387; 1009399; 1009417; 1009433; 1009439; 1009457; 1009483; 1009487; 1009499; 1009501; 1009507; 1009531; 1009537; 1009559; 1009573; 1009601; 1009609; 1009621; 1009627; 1009637; 1009643; 1009649; 1009651; 1009669; 1009727; 1009741; 1009747; 1009781; 1009787; 1009807; 1009819; 1009837; 1009843; 1009859; 1009873; 1009901; 1009909; 1009927; 1009937; 1009951; 1009963; 1009991; 1009993; 1009997; 1010003; 1010033; 1010069; 1010081; 1010083; 1010129; 1010131; 1010143; 1010167; 1010179; 1010201; 1010203; 1010237; 1010263; 1010291; 1010297; 1010329; 1010353; 1010357; 1010381; 1010407; 1010411; 1010419; 1010423; 1010431; 1010461; 1010467; 1010473; 1010491; 1010501; 1010509; 1010519; 1010549; 1010567; 1010579; 1010617; 1010623; 1010627; 1010671; 1010683; 1010687; 1010717; 1010719; 1010747; 1010749; 1010753; 1010759; 1010767; 1010771; 1010783; 1010791; 1010797; 1010809; 1010833; 1010843; 1010861; 1010881; 1010897; 1010899; 1010903; 1010917; 1010929; 1010957; 1010981; 1010983; 1010993; 1011001; 1011013; 1011029; 1011037; 1011067; 1011071; 1011077; 1011079; 1011091; 1011107; 1011137; 1011139; 1011163; 1011167; 1011191; 1011217; 1011221; 1011229; 1011233; 1011239; 1011271; 1011277; 1011281; 1011289; 1011331; 1011343; 1011349; 1011359; 1011371; 1011377; 1011391; 1011397; 1011407; 1011431; 1011443; 1011509; 1011539; 1011553; 1011559; 1011583; 1011587; 1011589; 1011599; 1011601; 1011631; 1011641; 1011649; 1011667; 1011671; 1011677; 1011697; 1011719; 1011733; 1011737; 1011749; 1011763; 1011779; 1011797; 1011799; 1011817; 1011827; 1011889; 1011893; 1011917; 1011937; 1011943; 1011947; 1011961; 1011973; 1011979; 1012007; 1012009; 1012031; 1012043; 1012049; 1012079; 1012087; 1012093; 1012097; 1012103; 1012133; 1012147; 1012159; 1012171; 1012183; 1012189; 1012201; 1012213; 1012217; 1012229; 1012241; 1012259; 1012261; 1012267; 1012279; 1012289; 1012307; 1012321; 1012369; 1012373; 1012379; 1012397; 1012399; 1012411; 1012421; 1012423; 1012433; 1012439; 1012447; 1012457; 1012463; 1012481; 1012489; 1012507; 1012513; 1012519; 1012523; 1012547; 1012549; 1012559; 1012573; 1012591; 1012597; 1012601; 1012619; 1012631; 1012633; 1012637; 1012657; 1012663; 1012679; 1012691; 1012699; 1012703; 1012717; 1012721; 1012733; 1012751; 1012763; 1012769; 1012771; 1012789; 1012811; 1012829; 1012831; 1012861; 1012903; 1012919; 1012931; 1012967; 1012981; 1012993; 1012997; 1013003; 1013009; 1013029; 1013041; 1013053; 1013063; 1013143; 1013153; 1013197; 1013203; 1013227; 1013237; 1013239; 1013249; 1013263; 1013267; 1013279; 1013291; 1013321; 1013329; 1013377; 1013399; 1013401; 1013429; 1013431; 1013471; 1013477; 1013501; 1013503; 1013527; 1013531; 1013533; 1013563; 1013569; 1013581; 1013603; 1013609; 1013627; 1013629; 1013641; 1013671; 1013681; 1013687; 1013699; 1013711; 1013713; 1013717; 1013729; 1013741; 1013767; 1013773; 1013791; 1013813; 1013819; 1013827; 1013833; 1013839; 1013843; 1013851; 1013879; 1013891; 1013893; 1013899; 1013921; 1013923; 1013933; 1013993; 1014007; 1014029; 1014037; 1014061; 1014089; 1014113; 1014121; 1014127; 1014131; 1014137; 1014149; 1014157; 1014161; 1014173; 1014193; 1014197; 1014199; 1014229; 1014257; 1014259; 1014263; 1014287; 1014301; 1014317; 1014319; 1014331; 1014337; 1014341; 1014359; 1014361; 1014371; 1014389; 1014397; 1014451; 1014457; 1014469; 1014487; 1014493; 1014521; 1014539; 1014547; 1014557; 1014571; 1014593; 1014617; 1014631; 1014641; 1014649; 1014677; 1014697; 1014719; 1014721; 1014731; 1014743; 1014749; 1014763; 1014779; 1014787; 1014817; 1014821; 1014833; 1014863; 1014869; 1014877; 1014887; 1014889; 1014907; 1014941; 1014953; 1014973; 1014989; 1015009; 1015039; 1015043; 1015051; 1015057; 1015061; 1015067; 1015073; 1015081; 1015093; 1015097; 1015123; 1015127; 1015139; 1015159; 1015163; 1015171; 1015199; 1015207; 1015277; 1015309; 1015349; 1015361; 1015363; 1015367; 1015369; 1015403; 1015409; 1015423; 1015433; 1015451; 1015453; 1015459; 1015463; 1015471; 1015481; 1015499; 1015501; 1015507; 1015517; 1015523; 1015541; 1015549; 1015559; 1015561; 1015571; 1015601; 1015603; 1015627; 1015661; 1015691; 1015697; 1015709; 1015723; 1015727; 1015739; 1015747; 1015753; 1015769; 1015813; 1015823; 1015829; 1015843; 1015853; 1015871; 1015877; 1015891; 1015897; 1015907; 1015913; 1015919; 1015967; 1015981; 1015991; 1016009; 1016011; 1016023; 1016027; 1016033; 1016051; 1016053; 1016069; 1016083; 1016089; 1016111; 1016123; 1016137; 1016143; 1016153; 1016159; 1016173; 1016201; 1016203; 1016221; 1016227; 1016231; 1016237; 1016263; 1016303; 1016339; 1016341; 1016357; 1016359; 1016371; 1016399; 1016401; 1016419; 1016423; 1016441; 1016453; 1016489; 1016497; 1016527; 1016567; 1016569; 1016573; 1016581; 1016597; 1016599; 1016611; 1016621; 1016641; 1016663; 1016681; 1016689; 1016731; 1016737; 1016749; 1016773; 1016777; 1016783; 1016789; 1016839; 1016843; 1016849; 1016879; 1016881; 1016891; 1016909; 1016921; 1016927; 1016929; 1016941; 1016947; 1016959; 1016971; 1017007; 1017011; 1017031; 1017041; 1017043; 1017061; 1017077; 1017097; 1017119; 1017131; 1017139; 1017157; 1017173; 1017179; 1017193; 1017199; 1017209; 1017227; 1017277; 1017293; 1017299; 1017301; 1017307; 1017311; 1017319; 1017323; 1017329; 1017347; 1017353; 1017361; 1017371; 1017377; 1017383; 1017391; 1017437; 1017439; 1017449; 1017473; 1017479; 1017481; 1017539; 1017551; 1017553; 1017559; 1017607; 1017613; 1017617; 1017623; 1017647; 1017649; 1017673; 1017683; 1017703; 1017713; 1017719; 1017721; 1017749; 1017781; 1017787; 1017799; 1017817; 1017827; 1017847; 1017851; 1017857; 1017859; 1017881; 1017889; 1017923; 1017953; 1017959; 1017997; 1018007; 1018019; 1018021; 1018057; 1018091; 1018097; 1018109; 1018123; 1018177; 1018201; 1018207; 1018217; 1018223; 1018247; 1018253; 1018271; 1018291; 1018301; 1018309; 1018313; 1018337; 1018357; 1018411; 1018421; 1018429; 1018439; 1018447; 1018471; 1018477; 1018489; 1018513; 1018543; 1018559; 1018583; 1018613; 1018621; 1018643; 1018649; 1018651; 1018669; 1018673; 1018679; 1018697; 1018709; 1018711; 1018729; 1018733; 1018763; 1018769; 1018777; 1018789; 1018807; 1018811; 1018813; 1018817; 1018859; 1018873; 1018879; 1018889; 1018903; 1018907; 1018931; 1018937; 1018949; 1018957; 1018967; 1018981; 1018987; 1018993; 1018999; 1019023; 1019033; 1019059; 1019069; 1019071; 1019077; 1019093; 1019119; 1019129; 1019173; 1019177; 1019197; 1019209; 1019237; 1019251; 1019257; 1019261; 1019267; 1019273; 1019281; 1019297; 1019329; 1019339; 1019351; 1019353; 1019357; 1019377; 1019399; 1019411; 1019413; 1019423; 1019443; 1019449; 1019453; 1019467; 1019471; 1019479; 1019503; 1019509; 1019531; 1019533; 1019537; 1019549; 1019563; 1019617; 1019639; 1019647; 1019657; 1019663; 1019687; 1019693; 1019699; 1019701; 1019713; 1019717; 1019723; 1019729; 1019731; 1019741; 1019747; 1019771; 1019783; 1019801; 1019819; 1019827; 1019839; 1019849; 1019857; 1019861; 1019873; 1019899; 1019903; 1019927; 1019971; 1020001; 1020007; 1020011; 1020013; 1020023; 1020037; 1020043; 1020049; 1020059; 1020077; 1020079; 1020101; 1020109; 1020113; 1020137; 1020143; 1020157; 1020163; 1020223; 1020233; 1020247; 1020259; 1020269; 1020293; 1020301; 1020329; 1020337; 1020353; 1020361; 1020379; 1020389; 1020401; 1020407; 1020413; 1020419; 1020431; 1020451; 1020457; 1020491; 1020517; 1020529; 1020541; 1020557; 1020583; 1020589; 1020599; 1020619; 1020631; 1020667; 1020683; 1020689; 1020707; 1020709; 1020743; 1020751; 1020757; 1020779; 1020797; 1020821; 1020823; 1020827; 1020839; 1020841; 1020847; 1020853; 1020881; 1020893; 1020907; 1020913; 1020931; 1020959; 1020961; 1020967; 1020973; 1020977; 1020979; 1020989; 1020991; 1020997; 1021001; 1021019; 1021043; 1021067; 1021073; 1021081; 1021087; 1021091; 1021093; 1021123; 1021127; 1021129; 1021157; 1021159; 1021183; 1021199; 1021217; 1021243; 1021253; 1021259; 1021261; 1021271; 1021283; 1021289; 1021291; 1021297; 1021301; 1021303; 1021327; 1021331; 1021333; 1021367; 1021369; 1021373; 1021381; 1021387; 1021403; 1021417; 1021429; 1021441; 1021457; 1021463; 1021483; 1021487; 1021541; 1021561; 1021571; 1021577; 1021621; 1021627; 1021651; 1021661; 1021663; 1021673; 1021697; 1021711; 1021747; 1021753; 1021759; 1021777; 1021793; 1021799; 1021807; 1021831; 1021837; 1021849; 1021861; 1021879; 1021897; 1021907; 1021919; 1021961; 1021963; 1021973; 1022011; 1022017; 1022033; 1022053; 1022059; 1022071; 1022083; 1022113; 1022123; 1022129; 1022137; 1022141; 1022167; 1022179; 1022183; 1022191; 1022201; 1022209; 1022237; 1022243; 1022249; 1022251; 1022291; 1022303; 1022341; 1022377; 1022381; 1022383; 1022387; 1022389; 1022429; 1022443; 1022449; 1022467; 1022491; 1022501; 1022503; 1022507; 1022509; 1022513; 1022519; 1022531] : list Z).
  set (trial := [2; 3; 5; 7; 11; 13; 17; 19; 23; 29; 31; 37; 41; 43; 47; 53; 59; 61; 67; 71; 73; 79; 83; 89; 97; 101; 103; 107; 109; 113; 127; 131; 137; 139; 149; 151; 157; 163; 167; 173; 179; 181; 191; 193; 197; 199; 211; 223; 227; 229; 233; 239; 241; 251; 257; 263; 269; 271; 277; 281; 283; 293; 307; 311; 313; 317; 331; 337; 347; 349; 353; 359; 367; 373; 379; 383; 389; 397; 401; 409; 419; 421; 431; 433; 439; 443; 449; 457; 461; 463; 467; 479; 487; 491; 499; 503; 509; 521; 523; 541; 547; 557; 563; 569; 571; 577; 587; 593; 599; 601; 607; 613; 617; 619; 631; 641; 643; 647; 653; 659; 661; 673; 677; 683; 691; 701; 709; 719; 727; 733; 739; 743; 751; 757; 761; 769; 773; 787; 797; 809; 811; 821; 823; 827; 829; 839; 853; 857; 859; 863; 877; 881; 883; 887; 907; 911; 919; 929; 937; 941; 947; 953; 967; 971; 977; 983; 991; 997; 1009; 1013; 1019; 1021] : list Z).
  assert (Hcover : forallb (fun d => existsb (fun q => (1 <? q) &&
    (Z.of_nat d mod q =? 0)) trial) (seq 2 1022) = true).
  { Time vm_compute. reflexivity. }
  assert (Hcheck : forallb (fun p =>
    (1000003 <=? p) && (p <=? 1022531) && (p mod 2 =? 1) &&
    forallb (fun q => negb (Z.eqb (p mod q) 0)) trial) ps = true).
  { Time vm_compute. reflexivity. }
  assert (Hsortcheck : forallb (fun xy => Z.ltb (fst xy) (snd xy))
    (combine ps (tl ps)) = true).
  { Time vm_compute. reflexivity. }
  assert (Hinfo : forall p, In p ps ->
    1000003 <= p <= 1999999 /\ prime p /\ p mod 2 = 1).
  { clear Hv. intros p Hin. apply forallb_forall with (x := p) in Hcheck; auto.
    repeat rewrite andb_true_iff in Hcheck.
    destruct Hcheck as [[[Hlo Hhi] Hodd] Htrial].
    apply Z.leb_le in Hlo. apply Z.leb_le in Hhi. apply Z.eqb_eq in Hodd.
    split; [lia|]. split; auto.
    apply covered_checker_sound__prime_witness with (ds := trial); auto; lia. }
  assert (Hlarge : 10^10000 < fold_right Z.mul 1 ps).
  { clear Hv Hcheck Hsortcheck Hcover.
    assert (Hlen : length ps = 1667%nat) by (vm_compute; reflexivity).
    assert (Hlower : Forall (fun p => 1000000 <= p) ps).
    { apply Forall_forall. intros p Hin. destruct (Hinfo p Hin) as [Hp _]. lia. }
    pose proof (product_lower__prime_witness ps 1000000 ltac:(lia) Hlower) as Hprod.
    rewrite Hlen in Hprod. change (1000000^1667 <= fold_right Z.mul 1 ps) in Hprod.
    replace 1000000 with (10^6) in Hprod by reflexivity.
    rewrite <- Z.pow_mul_r in Hprod by (vm_compute; congruence).
    change (10^10002 <= fold_right Z.mul 1 ps) in Hprod.
    eapply Z.lt_le_trans; [|exact Hprod]. apply Z.pow_lt_mono_r; (vm_compute; congruence). }
  destruct (find (fun p => negb (Z.eqb (v mod p) 0)) ps) as [q|] eqn:Hfind.
  - apply find_some in Hfind. destruct Hfind as [Hin Hnondiv].
    apply negb_true_iff in Hnondiv. apply Z.eqb_neq in Hnondiv.
    exists q. destruct (Hinfo q Hin) as [Hq [Hprime Hodd]]. auto.
  - exfalso.
    assert (Hprime : Forall prime ps).
    { apply Forall_forall. intros p Hin. exact (proj1 (proj2 (Hinfo p Hin))). }
    assert (Hdiv : (fold_right Z.mul 1 ps | v)).
    { apply product_divides__prime_witness; auto.
      - apply sorted_checker__prime_witness. exact Hsortcheck.
      - intros p Hin. apply Zmod_divide.
        + destruct (Hinfo p Hin) as [Hp _]. clear Hv Hlarge. lia.
        + apply find_none with (x := p) in Hfind; auto.
          apply negb_false_iff in Hfind. now apply Z.eqb_eq in Hfind. }
    assert (Hnz : v <> 0). { intro E. rewrite E in Hv. exact (Z.lt_irrefl 0 (proj1 Hv)). }
    pose proof (Zdivide_bounds _ _ Hdiv Hnz) as Hbound.
    assert (Hpow : 0 <= 10^10000) by (exact (Z.pow_nonneg 10 10000 (Z.lt_le_incl 0 10 eq_refl))).
    rewrite Z.abs_eq in Hbound by (eapply Z.le_trans; [exact Hpow|apply Z.lt_le_incl; exact Hlarge]).
    exact (Z.lt_irrefl _ (Z.lt_le_trans _ _ _ Hlarge (Z.le_trans _ _ _ Hbound (proj2 Hv)))).
Qed.
Lemma rem_zero_product__modulus_progress : forall s a p : Z,
 p <> 0 -> Z.rem a p = 0 -> Z.rem (s*a) p = 0.
Proof.
 intros s a p Hp Hr.
 pose proof (Z.quot_rem a p Hp) as He.
 replace (s*a) with ((s*(Z.quot a p))*p) by nia.
 apply Z.rem_mul. exact Hp.
Qed.
Lemma odd_gap__modulus_progress : forall p q : Z,
 p < q -> Z.rem p 2 = 1 -> Z.rem q 2 = 1 -> p+2 <= q.
Proof.
 intros p q Hlt Hp Hq.
 pose proof (Z.quot_rem p 2 ltac:(lia)).
 pose proof (Z.quot_rem q 2 ltac:(lia)).
 lia.
Qed.
Lemma odd_next__modulus_progress : forall p : Z,
 0 <= p -> Z.rem p 2 = 1 -> Z.rem (p+2) 2 = 1.
Proof.
 intros p Hp Hr.
 rewrite Z.rem_mod_nonneg by lia.
 replace (p+2) with (p+1*2) by ring.
 rewrite Z.mod_add by lia.
 rewrite <- Z.rem_mod_nonneg by lia.
 exact Hr.
Qed.
Lemma object_nonzero_residue__modulus_progress : forall ds len s v p,
 EquationObjectRep ds len s v -> 0 < Z.abs v -> p <> 0 ->
 Z.rem (decimal_value (sublist 0 len ds)) p <> 0 -> Z.rem v p <> 0.
Proof.
 intros ds len s v p HR Hnz Hp Hr.
 destruct HR as [Hl [Hd [Hv Hcanon]]].
 unfold EquationObjectValue in Hv.
 destruct Hcanon as [[Hs Hz] | [[Hs | Hs] Hlast]]; subst s.
 - rewrite Z.mul_0_l in Hv. subst v. simpl in Hnz. lia.
 - replace (-1 * decimal_value (sublist 0 len ds)) with (- decimal_value (sublist 0 len ds)) in Hv by ring. subst v.
   rewrite Z.rem_opp_l by exact Hp. lia.
 - rewrite Z.mul_1_l in Hv. subst v. exact Hr.
Qed.
Lemma divisor_odd__primality p a : p mod 2 = 1 -> (a | p) -> a mod 2 = 1.
Proof.
 intros Hp [b Hb].
 pose proof (Z.mod_pos_bound a 2 ltac:(lia)) as Ha.
 destruct (Z.eq_dec (a mod 2) 0) as [Hz|Hz]; [|lia].
 rewrite Hb, Z.mul_mod, Hz in Hp by lia.
 rewrite Z.mul_0_r in Hp. discriminate.
Qed.
Lemma odd_trial_prime__trial_division p d :
  3 <= p -> p mod 2 = 1 -> 3 <= d -> p < d*d ->
  (forall k, 3 <= k < d -> k mod 2 = 1 -> p mod k <> 0) -> prime p.
Proof.
 intros Hp Ho Hd Hsq Htrial.
 apply (proj1 (prime_alt p)); split; [lia|].
 intros a Ha Hdiv.
 destruct Hdiv as [b Hb].
 assert (Hbpos : 1 < b) by nia.
 assert (Haodd : a mod 2 = 1).
 { apply (divisor_odd__primality p a Ho). exists b; exact Hb. }
 assert (Hbodd : b mod 2 = 1).
 { apply (divisor_odd__primality p b Ho). exists a; nia. }
 assert (Ha3 : 3 <= a).
 { assert (a <> 2) by (intro He; rewrite He in Haodd; discriminate). lia. }
 assert (Hb3 : 3 <= b).
 { assert (b <> 2) by (intro He; rewrite He in Hbodd; discriminate). lia. }
 destruct (Z_lt_ge_dec a d) as [Had|Had].
 - apply (Htrial a ltac:(lia) Haodd).
   apply Z.mod_divide; [lia|exists b; exact Hb].
 - assert (Hbd : b < d) by nia.
   apply (Htrial b ltac:(lia) Hbodd).
   apply Z.mod_divide; [lia|exists a; nia].
Qed.
Lemma proper_divisor_not_prime__trial_division p d :
  3 <= d -> d*d <= p -> p mod d = 0 -> ~ prime p.
Proof.
 intros Hd Hsq Hmod Hprime.
 assert (Hdiv : (d | p)) by (apply Z.mod_divide; [lia|exact Hmod]).
 pose proof (prime_divisors p Hprime d Hdiv) as Hcases.
 destruct Hcases as [He|[He|[He|He]]]; nia.
Qed.
Lemma mod_linear__decimal_mod : forall a c d p,
  0 < p -> ((a mod p)*c+d) mod p = (a*c+d) mod p.
Proof.
  intros a c d p Hp.
  rewrite Z.add_mod by lia.
  rewrite Z.mul_mod_idemp_l by lia.
  rewrite <- Z.add_mod by lia.
  reflexivity.
Qed.
Lemma three_digit_scan_mod__decimal_mod : forall ds i len p a,
  2 <= i < len -> len <= Zlength ds -> 0 < p ->
  a = decimal_value (sublist (i+1) len ds) mod p ->
  (a*1000 + ((Znth i ds 0*100+Znth (i-1) ds 0*10)+Znth (i-2) ds 0)) mod p =
  decimal_value (sublist (i-2) len ds) mod p.
Proof.
  intros ds i len p a Hi Hl Hp Ha.
  rewrite (decimal_suffix_cons__modular_digit ds (i-2) len) by lia.
  replace (i-2+1) with (i-1) by lia.
  rewrite (decimal_suffix_cons__modular_digit ds (i-1) len) by lia.
  replace (i-1+1) with i by lia.
  rewrite (decimal_suffix_cons__modular_digit ds i len) by lia.
  rewrite Ha, mod_linear__decimal_mod by exact Hp.
  f_equal. ring.
Qed.
Lemma three_digit_scan__decimal_mod : forall ds len s v i p a,
  EquationObjectRep ds len s v -> 2 <= i < len ->
  len <= Zlength ds -> 0 < p -> 0 <= a ->
  a = Z.rem (decimal_value (sublist (i+1) len ds)) p ->
  Z.rem (a*1000 + ((Znth i ds 0*100+Znth (i-1) ds 0*10)+Znth (i-2) ds 0)) p =
  Z.rem (decimal_value (sublist (i-2) len ds)) p.
Proof.
  intros ds len s v i p a Hr Hi Hl Hp Ha He.
  pose proof (suffix_nonneg__modular_digit ds len s v (i+1) Hr ltac:(lia) Hl).
  pose proof (suffix_nonneg__modular_digit ds len s v (i-2) Hr ltac:(lia) Hl).
  pose proof (object_digit_bounds__modular_digit ds len s v i Hr ltac:(lia)).
  pose proof (object_digit_bounds__modular_digit ds len s v (i-1) Hr ltac:(lia)).
  pose proof (object_digit_bounds__modular_digit ds len s v (i-2) Hr ltac:(lia)).
  rewrite Z.rem_mod_nonneg in He by lia.
  rewrite !Z.rem_mod_nonneg by lia.
  eapply three_digit_scan_mod__decimal_mod; eauto.
Qed.
Lemma carry_entry__multiplication_carry : forall a old k s v x c,
 Zlength a = 10610 -> Zlength old = 10610 -> 1 <= k <= 10610 ->
 1 <= x -> 0 <= c -> EquationObjectRep old k s v ->
 (forall j, 0 <= j < k -> 0 <= Znth j a 0 <= 9) ->
 decimal_value (sublist 0 k a) + c*10^k = decimal_value (sublist 0 k old)*x ->
 (s<>0 -> decimal_value (sublist 0 k a)+c*10^k>0) /\
 (s=0 -> (k=1 /\ c=0) /\ Znth 0 a 0=0) /\
 (c=0 -> EquationObjectRep a k s (v*x)) /\
 s*(decimal_value (sublist 0 k a)+c*10^k)=v*x /\ -1<=s<=1.
Proof.
 intros a old k s v x c Ha Ho Hk Hx Hc HR Hd HE.
 pose proof (object_facts__multiplication_carry old k s v HR)
   as [HM [HS [HV HZ]]].
 destruct HS as [_ [Hsign Hzero]].
 rewrite !decimal_prefix_sum__multiplication_carry in HE |- * by lia.
 rewrite (decimal_prefix_sum__multiplication_carry old k ltac:(lia)) in HE.
 pose proof (decimal_magnitude_bounds__decimal_multiplication_carry old 0 k HM) as [HB HL].
 pose proof (decimal_bounds__decimal_multiplication_carry k a 0 ltac:(lia)
   ltac:(intros j Hj; replace (0+j) with j by lia; apply Hd; lia)) as HA.
 pose proof (Z.pow_pos_nonneg 10 k ltac:(lia) ltac:(lia)) as HP.
 assert (Hpositive : s<>0 -> EquationDecimal a 0 k+c*10^k>0).
 { intro Hs. assert (Hne : EquationDecimal old 0 k<>0) by (intro Hz; apply Hs; apply Hzero; exact Hz).
   assert (Hpos : 0<EquationDecimal old 0 k) by lia.
   pose proof (Z.mul_pos_pos (EquationDecimal old 0 k) x Hpos ltac:(lia)). lia. }
 assert (Hzeroa : s=0 -> (k=1 /\ c=0) /\ Znth 0 a 0=0).
 { intro Hs. pose proof (proj1 Hzero Hs) as HzeroOld.
   pose proof (decimal_canonical_zero__decimal_multiplication_carry old 0 k HM HzeroOld) as [Hke _].
   assert (c=0) by nia. subst k. rewrite decimal_one__decimal_multiplication_carry in HE.
    rewrite HzeroOld in HE. replace (0+0) with 0 in HE by lia.
    repeat split; auto; nia. }
 split; [exact Hpositive|]. split; [exact Hzeroa|]. split.
 - intro Hc0. apply signed_object__multiplication_carry; auto.
   + unfold EquationSignedDigits. split.
     * apply (multiplication_normalization__decimal_multiplication_carry a old k x HM Hx Hd). nia.
     * split; auto. split.
       -- intro Hs. pose proof (proj1 Hzero Hs). nia.
       -- intro Hz. apply Hzero. nia.
   + nia.
 - split; [nia|exact Hsign].
Qed.
Lemma carry_append__multiplication_carry : forall a k c,
 Zlength a = 10610 -> 1<=k<10610 -> 0<c ->
 (forall j, 0<=j<k -> 0<=Znth j a 0<=9) ->
 decimal_value (sublist 0 (k+1) (replace_Znth k (Z.rem c 10) a)) +
 (c ÷ 10)*10^(k+1) = decimal_value (sublist 0 k a)+c*10^k.
Proof.
 intros a k c Ha Hk Hc Hd.
 rewrite !decimal_prefix_sum__multiplication_carry by (rewrite ?Zlength_replace_Znth; lia).
 apply carry_decomposition__decimal_multiplication_carry; lia.
Qed.
Lemma carry_final__multiplication_carry : forall a k c s v,
 Zlength (replace_Znth k (Z.rem c 10) a)=10610 -> 1<=k<10610 ->
 0<c -> -1<=s<=1 -> s<>0 ->
 (forall j,0<=j<k -> 0<=Znth j a 0<=9) ->
 s*(decimal_value (sublist 0 k a)+c*10^k)=v ->
 c ÷ 10=0 -> EquationObjectRep (replace_Znth k (Z.rem c 10) a) (k+1) s v.
Proof.
 intros a k c s v Ha Hk Hc Hs Hnz Hd HE HQ.
 assert (Hlen : Zlength a=10610) by (rewrite Zlength_replace_Znth in Ha; exact Ha).
 pose proof (carry_append__multiplication_carry a k c Hlen Hk Hc Hd) as Hdec.
 assert (Hrem : 0<Z.rem c 10<=9).
 { rewrite Z.rem_mod_nonneg by lia. rewrite Z.quot_div_nonneg in HQ by lia.
   pose proof (Z.div_mod c 10 ltac:(lia)). pose proof (Z.mod_pos_bound c 10 ltac:(lia)). nia. }
 apply signed_object__multiplication_carry; try lia.
 - unfold EquationSignedDigits. split.
   + unfold EquationMagnitude. split; [lia|]. split.
     * intros j Hj. replace (0+j) with j by lia.
       destruct (Z.eq_dec j k) as [->|Hne].
       -- rewrite Znth_replace_Znth_Same by lia. lia.
       -- rewrite Znth_replace_Znth_Diff by lia. apply Hd. lia.
     * right. replace (0+(k+1)-1) with k by lia.
       rewrite Znth_replace_Znth_Same by lia. lia.
   + split; [exact Hs|]. split; [contradiction|]. intro Hz.
     pose proof (decimal_magnitude_bounds__decimal_multiplication_carry
       (replace_Znth k (Z.rem c 10) a) 0 (k+1)) as HB.
     assert (HM : EquationMagnitude (replace_Znth k (Z.rem c 10) a) 0 (k+1)).
     { unfold EquationMagnitude. split; [lia|]. split.
       - intros j Hj. replace (0+j) with j by lia. destruct (Z.eq_dec j k) as [->|Hne].
         + rewrite Znth_replace_Znth_Same by lia. lia.
         + rewrite Znth_replace_Znth_Diff by lia. apply Hd. lia.
       - right. replace (0+(k+1)-1) with k by lia. rewrite Znth_replace_Znth_Same by lia. lia. }
     specialize (HB HM). destruct HB as [_ HB]. specialize (HB ltac:(lia)). lia.
 - rewrite <- decimal_prefix_sum__multiplication_carry by (rewrite Zlength_replace_Znth; lia).
   nia.
Qed.
Lemma suffix_bound_inclusive__positive_add_result : forall c n x d,
  EquationFastPre c n x -> -1 <= d <= n -> 1 <= x <= 1000000 ->
  Z.abs (EquationSuffix c d n x) <= 10^(10000+6*(n-d)).
Proof.
  intros c n x d Hp Hd Hx.
  destruct Hp as [Hn [Hm [Hlen [Hall Hlead]]]].
  set (C := 10^10000).
  assert (HC : 0 <= C) by (apply Z.pow_nonneg; clear; lia).
  assert (Hcoeff : forall j, 0 <= j <= n -> Z.abs (Znth j c 0) <= C).
  { intros j Hj. rewrite Forall_forall in Hall. apply Hall.
    apply Znth_In_Zlength. clear - Hlen Hj. lia. }
  assert (Hk : forall k d, -1 <= d <= n -> n-d = Z.of_nat k ->
    999999 * Z.abs (EquationSuffix c d n x) <= C*(10^(6*(n-d))-1)).
  { induction k as [|k IH]; intros d0 Hd0 He.
    - assert (d0=n) by (clear - He; simpl in He; lia). subst d0.
      unfold EquationSuffix. rewrite sum_Z_range_empty by (clear; lia).
      replace (6*(n-n)) with 0 by (clear; lia). change (10^0) with 1.
      rewrite Z.abs_0, Z.sub_diag, !Z.mul_0_r. apply Z.le_refl.
    - assert (He' : n-(d0+1)=Z.of_nat k) by (clear - He; rewrite Nat2Z.inj_succ in He; lia).
      assert (Hr : 0<=d0+1<=n) by (clear - He Hd0; rewrite Nat2Z.inj_succ in He; lia).
      specialize (IH (d0+1) ltac:(clear - Hr; lia) He').
      pose proof (Hcoeff (d0+1) Hr) as Hc.
      pose proof (suffix_step__capacity_and_positive_addition c (d0+1) n x Hr) as Hs.
      replace (d0+1-1) with d0 in Hs by (clear; lia). rewrite Hs.
      pose proof (Z.abs_triangle (Znth (d0+1) c 0) (EquationSuffix c (d0+1) n x*x)) as Ha.
      rewrite Z.abs_mul, (Z.abs_eq x ltac:(clear - Hx; lia)) in Ha.
      replace (6*(n-d0)) with (6*(n-(d0+1))+6) by (clear; lia).
      rewrite Z.pow_add_r by (clear - Hr; lia). change (10^6) with 1000000.
      pose proof (Z.abs_nonneg (EquationSuffix c (d0+1) n x)) as Hz.
      set (P := 10^(6*(n-(d0+1)))) in *. clearbody P C.
      clear Hcoeff Hall. nia. }
  pose proof (Hk (Z.to_nat (n-d)) d Hd ltac:(rewrite Z2Nat.id; clear - Hd; lia)) as Hb.
  replace (10000+6*(n-d)) with (10000+(6*(n-d))) by (clear; lia).
  rewrite Z.pow_add_r by (clear - Hd; lia). fold C.
  pose proof (Z.abs_nonneg (EquationSuffix c d n x)).
  set (P := 10^(6*(n-d))) in *. clearbody P C.
  clear Hcoeff Hall Hk. nia.
Qed.
Lemma object_capacity_inclusive__positive_add_result : forall cs n x d ds len s,
  EquationFastPre cs n x -> -1<=d<=n -> 1<=x<=1000000 ->
  EquationObjectRep ds len s (EquationSuffix cs d n x) ->
  len <= 10001+6*(n-d).
Proof.
  intros cs n x d ds len s Hp Hd Hx Ho.
  pose proof (suffix_bound_inclusive__positive_add_result cs n x d Hp Hd Hx) as Hb.
  pose proof (object_exponent_length__coefficient_objects ds len s _
    (10000+6*(n-d)) Ho Hb ltac:(lia)). lia.
Qed.
Lemma horner_add_no_carry_inclusive__positive_add_result : forall cs n x d a old b la lb lim s,
  EquationFastPre cs n x -> 0<=d<=n -> 1<=x<=1000000 ->
  Zlength a=10610 -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s (EquationSuffix cs d n x*x) ->
  EquationObjectRep b lb s (Znth d cs 0) ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a) = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep a lim s (EquationSuffix cs (d-1) n x) /\ lim<=10001+6*(n-(d-1)).
Proof.
  intros cs n x d a old b la lb lim s Hp Hd Hx Ha Hsn Hlim Hbound Ho Hb Hdigits Hsum.
  pose proof (object_length__positive_add_result old la s _ Ho) as Hla.
  pose proof (object_length__positive_add_result b lb s _ Hb) as Hlb.
  assert (Hr : EquationObjectRep a lim s (EquationSuffix cs d n x*x+Znth d cs 0)).
  { eapply sum_no_carry__positive_add_result; eauto; lia. }
  replace (EquationSuffix cs d n x*x+Znth d cs 0) with (EquationSuffix cs (d-1) n x) in Hr.
  - split; [exact Hr|]. eapply object_capacity_inclusive__positive_add_result; eauto; lia.
  - rewrite suffix_step__capacity_and_positive_addition by lia. ring.
Qed.
Lemma horner_add_with_carry_inclusive__positive_add_result : forall cs n x d a old b la lb lim s,
  EquationFastPre cs n x -> 0<=d<=n -> 1<=x<=1000000 ->
  Zlength a=10610 -> s<>0 -> lim=Z.max la lb -> lim<=10607 ->
  EquationObjectRep old la s (EquationSuffix cs d n x*x) ->
  EquationObjectRep b lb s (Znth d cs 0) ->
  (forall j, 0<=j<lim -> 0<=Znth j a 0<=9) ->
  decimal_value(sublist 0 lim a)+10^lim = decimal_value(sublist 0 la old)+decimal_value(sublist 0 lb b) ->
  EquationObjectRep (replace_Znth lim 1 a) (lim+1) s (EquationSuffix cs (d-1) n x) /\
  lim+1<=10001+6*(n-(d-1)).
Proof.
  intros cs n x d a old b la lb lim s Hp Hd Hx Ha Hsn Hlim Hbound Ho Hb Hdigits Hsum.
  pose proof (object_length__positive_add_result old la s _ Ho) as Hla.
  pose proof (object_length__positive_add_result b lb s _ Hb) as Hlb.
  assert (Hr : EquationObjectRep (replace_Znth lim 1 a) (lim+1) s (EquationSuffix cs d n x*x+Znth d cs 0)).
  { eapply sum_with_carry__positive_add_result; eauto; lia. }
  replace (EquationSuffix cs d n x*x+Znth d cs 0) with (EquationSuffix cs (d-1) n x) in Hr.
  - split; [exact Hr|]. eapply object_capacity_inclusive__positive_add_result; eauto; lia.
  - rewrite suffix_step__capacity_and_positive_addition by lia. ring.
Qed.
Lemma suffix_bound_inclusive__inclusive_capacity : forall c n x d,
  EquationFastPre c n x -> -1 <= d <= n -> 1 <= x <= 1000000 ->
  Z.abs (EquationSuffix c d n x) <= 10^(10000+6*(n-d)).
Proof.
  intros c n x d Hp Hd Hx.
  destruct Hp as [Hn [Hm [Hlen [Hall Hlead]]]].
  set (C := 10^10000).
  assert (HC : 0 <= C) by (apply Z.pow_nonneg; clear; lia).
  assert (Hcoeff : forall j, 0 <= j <= n -> Z.abs (Znth j c 0) <= C).
  { intros j Hj. rewrite Forall_forall in Hall. apply Hall.
    apply Znth_In_Zlength. clear - Hlen Hj. lia. }
  assert (Hk : forall k d, -1 <= d <= n -> n-d = Z.of_nat k ->
    999999 * Z.abs (EquationSuffix c d n x) <= C*(10^(6*(n-d))-1)).
  { induction k as [|k IH]; intros d0 Hd0 He.
    - assert (d0=n) by (clear - He; simpl in He; lia). subst d0.
      unfold EquationSuffix. rewrite sum_Z_range_empty by (clear; lia).
      replace (6*(n-n)) with 0 by (clear; lia). change (10^0) with 1.
      rewrite Z.abs_0, Z.sub_diag, !Z.mul_0_r. apply Z.le_refl.
    - assert (He' : n-(d0+1)=Z.of_nat k) by (clear - He; rewrite Nat2Z.inj_succ in He; lia).
      assert (Hr : 0<=d0+1<=n) by (clear - He Hd0; rewrite Nat2Z.inj_succ in He; lia).
      specialize (IH (d0+1) ltac:(clear - Hr; lia) He').
      pose proof (Hcoeff (d0+1) Hr) as Hc.
      pose proof (suffix_step__capacity_and_positive_addition c (d0+1) n x Hr) as Hs.
      replace (d0+1-1) with d0 in Hs by (clear; lia). rewrite Hs.
      pose proof (Z.abs_triangle (Znth (d0+1) c 0) (EquationSuffix c (d0+1) n x*x)) as Ha.
      rewrite Z.abs_mul, (Z.abs_eq x ltac:(clear - Hx; lia)) in Ha.
      replace (6*(n-d0)) with (6*(n-(d0+1))+6) by (clear; lia).
      rewrite Z.pow_add_r by (clear - Hr; lia). change (10^6) with 1000000.
      pose proof (Z.abs_nonneg (EquationSuffix c (d0+1) n x)) as Hz.
      set (P := 10^(6*(n-(d0+1)))) in *. clearbody P C.
      clear Hcoeff Hall. nia. }
  pose proof (Hk (Z.to_nat (n-d)) d Hd ltac:(rewrite Z2Nat.id; clear - Hd; lia)) as Hb.
  replace (10000+6*(n-d)) with (10000+(6*(n-d))) by (clear; lia).
  rewrite Z.pow_add_r by (clear - Hd; lia). fold C.
  pose proof (Z.abs_nonneg (EquationSuffix c d n x)).
  set (P := 10^(6*(n-d))) in *. clearbody P C.
  clear Hcoeff Hall Hk. nia.
Qed.
Lemma object_capacity_inclusive__trim_normalize : forall cs n x d ds len s,
  EquationFastPre cs n x -> -1<=d<=n -> 1<=x<=1000000 ->
  EquationObjectRep ds len s (EquationSuffix cs d n x) ->
  len <= 10001+6*(n-d).
Proof.
  intros cs n x d ds len s Hp Hd Hx Ho.
  pose proof (suffix_bound_inclusive__inclusive_capacity cs n x d Hp Hd Hx) as Hb.
  pose proof (object_exponent_length__coefficient_objects ds len s _
    (10000+6*(n-d)) Ho Hb ltac:(lia)). lia.
Qed.
Lemma fast_bound__coefficient_extraction : forall cs n m i,
 EquationFastPre cs n m -> 0 <= i <= n -> Z.abs (Znth i cs 0) <= 10^10000.
Proof.
 intros cs n m i [_ [_ [Hlen [Hbound Hnz]]]] Hi.
 apply (proj1 (Forall_Znth (fun a : Z => Z.abs a <= 10^10000) 0 cs) Hbound i).
 lia.
Qed.
Lemma fast_bound__coefficient_setup : forall cs n m i,
 EquationFastPre cs n m -> 0 <= i <= n -> Z.abs (Znth i cs 0) <= 10^10000.
Proof.
 intros cs n m i [_ [_ [Hlen [Hbound Hnz]]]] Hi.
 apply (proj1 (Forall_Znth (fun a : Z => Z.abs a <= 10^10000) 0 cs) Hbound i).
 lia.
Qed.
Lemma object_decode__coefficient_setup : forall ds len sign v,
 EquationObjectRep ds len sign v -> v = EquationObjectValue sign (sublist 0 len ds).
Proof. intros ds len sign v [_ [_ [H _]]]. exact H. Qed.
Lemma residues_update__coefficient_residues : forall cs p i rs v,
  EquationResidues cs p i rs -> 0 <= i < Zlength rs ->
  0 <= v < p /\ v = Znth i cs 0 mod p ->
  EquationResidues cs p (i+1) (replace_Znth i v rs).
Proof.
  intros cs p i rs v Hprefix Hi Hv.
  unfold EquationResidues in *.
  eapply residue_prefix_update__coefficient_residues; eauto.
Qed.
Lemma polynomial_horner__class_capacity : forall cs x,
 EquationPolynomial cs x = fold_right (fun a v => a+x*v) 0 cs.
Proof.
 intros cs x. induction cs as [|a cs IH].
 - unfold EquationPolynomial. rewrite Zlength_nil.
   rewrite sum_Z_range_empty by lia. reflexivity.
 - unfold EquationPolynomial in *. rewrite Zlength_cons.
   pose proof (Zlength_nonneg cs).
   rewrite sum_Z_range_cons by lia. rewrite Znth0_cons.
   cbn [Z.pow fold_right]. rewrite Z.mul_1_r.
   f_equal. replace (Z.succ (Zlength cs)) with (Zlength cs+1) by lia.
   change 1 with (0+1). rewrite sum_Z_range_shift_1.
   rewrite <- IH, <- sum_Z_range_factor_l.
   apply sum_Z_range_ext. intros i Hi.
   rewrite Znth_cons by lia. replace (i+1-1) with i by lia.
   rewrite Z.pow_add_r by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma synthetic_division__class_capacity : forall cs r,
 cs <> [] -> exists q,
 length cs = S (length q) /\
 (cs <> [hd 0 cs] -> last q 0 = last cs 0) /\
 (forall x, fold_right (fun a v => a+x*v) 0 cs =
  fold_right (fun a v => a+r*v) 0 cs +
  (x-r)*fold_right (fun a v => a+x*v) 0 q).
Proof.
 induction cs as [|a cs IH]; intros r Hne; [contradiction|].
 destruct cs as [|b bs].
 - exists []. cbn. split; [reflexivity|]. split.
   + intro H. exfalso. apply H. reflexivity.
   + intro x. ring.
 - destruct (IH r ltac:(discriminate)) as [q [Hlen [Hlast Hval]]].
   exists (fold_right (fun a v => a+r*v) 0 (b::bs)::q).
   split; [cbn in *; lia|]. split.
   + intros _. destruct bs as [|c bs].
     * cbn in Hlen. destruct q; [cbn; ring|cbn in Hlen; lia].
     * assert (Hq : q <> []) by (intro E; rewrite E in Hlen; cbn in Hlen; lia).
       destruct q as [|z qs]; [contradiction|].
       cbn [last] in *. apply Hlast. discriminate.
    + intro x.
      change (a+x*fold_right (fun a v => a+x*v) 0 (b::bs) =
        a+r*fold_right (fun a v => a+r*v) 0 (b::bs) +
        (x-r)*(fold_right (fun a v => a+r*v) 0 (b::bs) +
          x*fold_right (fun a v => a+x*v) 0 q)).
      rewrite (Hval x). ring.
Qed.
Lemma horner_root_bound__class_capacity : forall k cs p xs,
 (length cs = S k)%nat -> prime p -> last cs 0 mod p <> 0 ->
 NoDup xs ->
 (forall x, In x xs -> 0 <= x < p /\
   fold_right (fun a v => a+x*v) 0 cs mod p=0) ->
 (length xs <= k)%nat.
Proof.
 induction k using lt_wf_ind. intros cs p xs Hlen Hp Htop Hnd Hr.
 destruct xs as [|r xs]; [cbn; lia|].
 inversion Hnd as [|? ? Hnot Htail]; subst.
 pose proof (Hr r (or_introl eq_refl)) as [Hrb Hrr].
 assert (Hp0 : p <> 0) by (destruct Hp; lia).
 destruct cs as [|a cs]; [discriminate|].
 destruct cs as [|b bs].
 - cbn in Hlen, Hrr, Htop. rewrite Z.mul_0_r, Z.add_0_r in Hrr.
   contradiction.
 - destruct (synthetic_division__class_capacity (a::b::bs) r ltac:(discriminate))
     as [q [Hqlen [Hqlast Hval]]].
   assert (Hk : (0 < k)%nat) by (cbn in Hlen; lia).
   assert (HQ : (length q = S (k-1))%nat) by lia.
   assert (Htopq : last q 0 mod p <> 0).
   { rewrite Hqlast by discriminate. exact Htop. }
   assert (Hrootsq : forall x, In x xs -> 0<=x<p /\
     fold_right (fun a v => a+x*v) 0 q mod p=0).
   { intros x Hin. pose proof (Hr x (or_intror Hin)) as [Hxb Hxr].
     split; [exact Hxb|].
     pose proof (Hval x) as He.
     assert (HD : (p | (x-r)*fold_right (fun a v => a+x*v) 0 q)).
     { apply (proj1 (Z.mod_divide _ _ Hp0)).
       replace ((x-r)*fold_right (fun a v => a+x*v) 0 q)
         with (fold_right (fun a v => a+x*v) 0 (a::b::bs)-
               fold_right (fun a v => a+r*v) 0 (a::b::bs)) by lia.
       rewrite Zminus_mod, Hxr, Hrr. apply Z.mod_0_l; exact Hp0. }
     destruct (prime_mult p Hp _ _ HD) as [Hdiv|Hdiv].
     - destruct Hdiv as [t Ht].
       assert (x<>r) by (intro E; subst; contradiction).
       assert (t=0) by nia. subst t. nia.
     - apply (proj2 (Z.mod_divide _ _ Hp0)). exact Hdiv. }
   pose proof (H (k-1)%nat ltac:(lia) q p xs HQ Hp Htopq Htail Hrootsq).
   cbn. lia.
Qed.
Lemma last_Znth__class_capacity : forall cs : list Z,
 cs <> [] -> last cs 0 = Znth (Zlength cs-1) cs 0.
Proof.
 induction cs as [|a cs IH]; intro Hne; [contradiction|].
 destruct cs as [|b bs].
 - rewrite Zlength_cons, Zlength_nil. change (Z.succ 0-1) with 0.
   rewrite Znth0_cons. reflexivity.
 - change (last (b::bs) 0 = Znth (Zlength (a::b::bs)-1) (a::b::bs) 0).
   rewrite Zlength_cons. rewrite Znth_cons by (rewrite Zlength_cons; pose proof (Zlength_nonneg bs); lia).
   replace (Z.succ (Zlength (b::bs))-1-1) with (Zlength (b::bs)-1) by lia.
   apply IH. discriminate.
Qed.
Lemma polynomial_distinct_roots__class_capacity : forall cs n p xs,
 prime p -> Zlength cs=n+1 -> 0<=n -> Znth n cs 0 mod p <> 0 ->
 NoDup xs ->
 (forall x, In x xs -> 0<=x<p /\ EquationPolynomial cs x mod p=0) ->
 Zlength xs<=n.
Proof.
 intros cs n p xs Hp Hl Hn Htop Hnd Hr.
 assert (Hcs : cs<>[]) by (intro E; rewrite E, Zlength_nil in Hl; lia).
 assert (Hlast : last cs 0 mod p<>0).
 { rewrite last_Znth__class_capacity by exact Hcs. rewrite Hl.
   replace (n+1-1) with n by lia. exact Htop. }
 pose proof (horner_root_bound__class_capacity (Z.to_nat n) cs p xs
   ltac:(rewrite Zlength_correct in Hl; lia) Hp Hlast Hnd
   ltac:(intros x Hin; pose proof (Hr x Hin) as [Hb HE]; split; [exact Hb|];
     rewrite <- polynomial_horner__class_capacity; exact HE)) as HH.
 rewrite Zlength_correct. lia.
Qed.
Lemma mono_NoDup__modular_root_classes : forall xs, mono_inc xs -> NoDup xs.
Proof.
 induction xs as [|a xs IH]; intro HM; [constructor|].
 apply mono_inc_cons in HM. destruct HM as [HF HM].
 constructor; [|apply IH; exact HM]. intro Hin.
 rewrite Forall_forall in HF. specialize (HF a Hin). lia.
Qed.
Lemma classes_append__modular_root_classes : forall cs p r xs,
 EquationClasses cs p r xs -> 0<=r -> EquationPolynomial cs r mod p=0 ->
 EquationClasses cs p (r+1) (xs++[r]).
Proof.
 intros cs p r xs [HM HE] Hr Hroot. split.
 - apply mono_inc_iff_ind. apply mono_inc_ind_app. split.
   + apply mono_inc_iff_ind. exact HM.
   + split; [apply mono_inc_iff_ind; apply mono_inc_single|].
     intros a b Ha Hb. cbn in Hb. destruct Hb as [<-|[]].
     apply HE in Ha. lia.
 - intro x. rewrite in_app_iff. cbn. rewrite HE.
   split.
   + intros [[Hb Hz]|[<-|[]]]; split; [lia|exact Hz|lia|exact Hroot].
   + intros [Hb Hz]. destruct (Z.eq_dec r x) as [->|Hne].
     * right. auto.
     * left. split; [lia|exact Hz].
Qed.
Lemma root_prefix_update__modular_root_classes : forall (cl : list Z) k r,
 0<=k<Zlength cl ->
 sublist 0 (k+1) (replace_Znth k r cl) = sublist 0 k cl ++ [r].
Proof.
 intros cl k r Hk. apply (proj2 (list_eq_ext _ _ 0)). split.
 - rewrite Zlength_app, !Zlength_sublist, Zlength_cons, Zlength_nil
     by (rewrite ?Zlength_replace_Znth; lia). lia.
 - intros i Hi. rewrite Zlength_sublist in Hi by (rewrite Zlength_replace_Znth; lia).
   rewrite Znth_sublist0 by lia. destruct (Z.eq_dec i k) as [->|Hne].
   + rewrite Znth_replace_Znth_Same by lia.
     rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
     rewrite Zlength_sublist by lia. replace (k-(k-0)) with 0 by lia.
     reflexivity.
   + rewrite Znth_replace_Znth_Diff by lia.
     rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
     rewrite Znth_sublist0 by lia. reflexivity.
Qed.
Lemma classes_skip__modular_root_classes : forall cs p r xs,
  EquationClasses cs p r xs ->
  EquationPolynomial cs r mod p <> 0 ->
  EquationClasses cs p (r+1) xs.
Proof.
  intros cs p r xs [Hmono Hmem] Hnonroot.
  split; [exact Hmono|]. intros x. rewrite Hmem. split.
  - intros [Hx Heq]. split; [lia|exact Heq].
  - intros [Hx Heq]. split; [|exact Heq].
    destruct (Z.eq_dec x r); [subst; contradiction|lia].
Qed.
Lemma polynomial_roots_bound__modular_root_classes : forall cs n p xs,
 prime p -> Zlength cs=n+1 -> 0<=n -> Znth n cs 0 mod p <> 0 ->
 NoDup xs ->
 (forall x, In x xs -> 0<=x<p /\ EquationPolynomial cs x mod p=0) ->
 Zlength xs<=n.
Proof. exact polynomial_distinct_roots__class_capacity. Qed.
Lemma block_skip_tail__root_block_control : forall cs m base classes j c out,
  mono_inc classes -> Zlength classes = c -> 0 <= j < c ->
  base + Znth j classes 0 > m ->
  EquationBlockRoots cs m base classes j out ->
  EquationBlockRoots cs m base classes c out.
Proof.
  intros cs m base classes j c out Hmono Hlen Hj Hbig [Hout Hmem].
  split; [exact Hout|]. intros x. rewrite Hmem.
  split.
  - intros [Hx [Hr Hv]]. split; [exact Hx|]. split; [exact Hr|].
    destruct Hv as [Hv|[k [Hk He]]]; [left; exact Hv|].
    right. exists k. split; [lia|exact He].
  - intros [Hx [Hr Hv]]. split; [exact Hx|]. split; [exact Hr|].
    destruct Hv as [Hv|[k [Hk He]]]; [left; exact Hv|].
    destruct (Z_lt_ge_dec k j) as [Hkj|Hjk].
    + right. exists k. split; [lia|exact He].
    + destruct (Z.eq_dec j k) as [Heq|Hne].
      * subst k. lia.
      * pose proof (Hmono j k ltac:(lia) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma block_skip_one__root_block_control : forall cs m base classes j out,
  (base + Znth j classes 0 = 0 \/
   EquationPolynomial cs (base + Znth j classes 0) <> 0) ->
  EquationBlockRoots cs m base classes j out ->
  EquationBlockRoots cs m base classes (j+1) out.
Proof.
  intros cs m base classes j out Hskip [Hout Hmem].
  split; [exact Hout|]. intros x. rewrite Hmem. split.
  - intros [Hx [Hr Hv]]. split; [exact Hx|]. split; [exact Hr|].
    destruct Hv as [Hv|[k [Hk He]]]; [left; exact Hv|].
    right. exists k. split; [lia|exact He].
  - intros [Hx [Hr Hv]]. split; [exact Hx|]. split; [exact Hr|].
    destruct Hv as [Hv|[k [Hk He]]]; [left; exact Hv|].
    destruct (Z.eq_dec k j) as [Heq|Hne].
    + subst k x. destruct Hskip; [lia|contradiction].
    + right. exists k. split; [lia|exact He].
Qed.
Lemma block_skip_root__root_block_control : forall cs m base classes j out x,
  EquationBlockRoots cs m base classes j out ->
  x = base + Znth j classes 0 -> EquationPolynomial cs x <> 0 ->
  EquationBlockRoots cs m base classes (j+1) out.
Proof.
  intros cs m base classes j out x [Hmono Hout] Hx Hnot.
  split; [exact Hmono|]. intro y. rewrite Hout. split.
  - intros [Hr [Hp Ho]]. split; [exact Hr|]. split; [exact Hp|].
    destruct Ho as [Ho|[k [Hk Ho]]]; [left; exact Ho|].
    right. exists k. split; [lia|exact Ho].
  - intros [Hr [Hp Ho]]. split; [exact Hr|]. split; [exact Hp|].
    destruct Ho as [Ho|[k [Hk Ho]]]; [left; exact Ho|].
    destruct (Z_lt_dec k j) as [Hlt|Hge].
    + right. exists k. split; [lia|exact Ho].
    + assert (k=j) by lia. subst k. exfalso. apply Hnot.
      replace x with y by lia. exact Hp.
Qed.
Lemma power_mod_congruent__root_block_control : forall x y p n,
  0 < p -> 0 <= n -> x mod p = y mod p ->
  x^n mod p = y^n mod p.
Proof.
  intros x y p n Hp Hn He.
  replace n with (Z.of_nat (Z.to_nat n)) by lia.
  induction (Z.to_nat n) as [|k IH].
  - reflexivity.
  - rewrite Nat2Z.inj_succ, !Z.pow_succ_r by lia.
    rewrite (Z.mul_mod x (x ^ Z.of_nat k) p),
      (Z.mul_mod y (y ^ Z.of_nat k) p) by lia.
    rewrite He, IH. reflexivity.
Qed.
Lemma add_mod_congruent__root_block_control : forall a b c d p,
  0 < p -> a mod p = c mod p -> b mod p = d mod p ->
  (a+b) mod p = (c+d) mod p.
Proof.
  intros a b c d p Hp Ha Hb.
  rewrite (Z.add_mod a b p), (Z.add_mod c d p) by lia.
  rewrite Ha,Hb. reflexivity.
Qed.
Lemma mul_mod_congruent__root_block_control : forall a b c d p,
  0 < p -> a mod p = c mod p -> b mod p = d mod p ->
  (a*b) mod p = (c*d) mod p.
Proof.
  intros a b c d p Hp Ha Hb.
  rewrite (Z.mul_mod a b p), (Z.mul_mod c d p) by lia.
  rewrite Ha,Hb. reflexivity.
Qed.
Lemma prefix_mod_congruent__root_block_control : forall cs x y p k,
  0 < p -> x mod p = y mod p ->
  Sum.sum (fun i : Z => 0 <= i < Z.of_nat k)
    (fun i => Znth i cs 0 * x^i) mod p =
  Sum.sum (fun i : Z => 0 <= i < Z.of_nat k)
    (fun i => Znth i cs 0 * y^i) mod p.
Proof.
  intros cs x y p k Hp He. induction k as [|k IH].
  - rewrite !sum_Z_range_empty by lia. reflexivity.
  - rewrite Nat2Z.inj_succ.
    replace (Z.succ (Z.of_nat k)) with (Z.of_nat k+1) by lia.
    rewrite !sum_Z_range_extend_right by lia.
    apply add_mod_congruent__root_block_control; [exact Hp|exact IH|].
    apply mul_mod_congruent__root_block_control; [exact Hp|reflexivity|].
    apply power_mod_congruent__root_block_control; try lia; exact He.
Qed.
Lemma polynomial_periodic__root_block_control : forall cs x y p,
  0 < p -> x mod p = y mod p ->
  EquationPolynomial cs x mod p = EquationPolynomial cs y mod p.
Proof.
  intros cs x y p Hp He. unfold EquationPolynomial.
  rewrite (Zlength_correct cs).
  apply prefix_mod_congruent__root_block_control; assumption.
Qed.
Lemma member_index__root_block_control : forall (l:list Z) x,
  In x l -> exists k, 0 <= k < Zlength l /\ x = Znth k l 0.
Proof.
  intros l x H. apply In_nth with (d:=0) in H.
  destruct H as [k [Hk He]]. exists (Z.of_nat k).
  rewrite Zlength_correct. split; [lia|].
  unfold Znth. rewrite Nat2Z.id. symmetry. exact He.
Qed.
Lemma index_member__root_block_control : forall (l:list Z) k,
  0 <= k < Zlength l -> In (Znth k l 0) l.
Proof.
  intros l k Hk. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hk. lia.
Qed.
Lemma block_advance__root_block_control : forall cs m base small classes out,
  0 <= base -> 0 < small -> base mod small = 0 ->
  EquationClasses cs small (Z.min m (small-1)+1) classes ->
  EquationBlockRoots cs m base classes (Zlength classes) out ->
  EquationBlockRoots cs m (base+small) classes 0 out.
Proof.
  intros cs m base small classes out Hb Hp Hmod [Hinc Hclasses] [Ho Hroots].
  split; [exact Ho|]. intro x. rewrite Hroots.
  split.
  - intros [Hx [Hr Hcovered]]. split; [exact Hx|]. split; [exact Hr|].
    destruct Hcovered as [Hpast|[k [Hk He]]].
    + left. lia.
    + pose proof (index_member__root_block_control classes k Hk) as Hin.
      apply Hclasses in Hin. destruct Hin as [[Hlo Hhi] Hzero].
      pose proof (Z.le_min_r m (small-1)). left. lia.
  - intros [Hx [Hr [Hpast|[k [Hk He]]]]]; [|lia].
    split; [exact Hx|]. split; [exact Hr|].
    destruct (Z_lt_ge_dec x base) as [Hbefore|Hafter]; [left; exact Hbefore|].
    right.
    assert (Hrange : 0 <= x-base < Z.min m (small-1)+1).
    { pose proof (Z.min_glb m (small-1) (x-base) ltac:(lia) ltac:(lia)). lia. }
    assert (Heqmod : x mod small = (x-base) mod small).
    { replace x with ((x-base)+base) at 1 by ring.
      rewrite Z.add_mod by lia. rewrite Hmod, Z.add_0_r, Z.mod_mod by lia.
      reflexivity. }
    assert (Hin : In (x-base) classes).
    { apply Hclasses. split; [exact Hrange|].
      rewrite <- (polynomial_periodic__root_block_control cs x (x-base) small Hp Heqmod).
      rewrite Hr, Z.mod_0_l by lia. reflexivity. }
    destruct (member_index__root_block_control classes (x-base) Hin) as [k [Hk He]].
    exists k. split; [exact Hk|]. lia.
Qed.
Lemma nth_member__large_horner : forall (l:list Z) i,
  0 <= i < Zlength l -> In (Znth i l 0) l.
Proof.
 intros l i Hi. unfold Znth. apply nth_In.
 rewrite Zlength_correct in Hi. lia.
Qed.
Lemma increasing_interval_length__large_horner : forall l lo hi,
 mono_inc l -> lo <= hi ->
 (forall y, In y l -> lo <= y < hi) -> Zlength l <= hi-lo.
Proof.
 induction l as [|a l IH]; intros lo hi Hmono Hlh Hbounds.
 - rewrite Zlength_nil. lia.
 - apply mono_inc_cons in Hmono. destruct Hmono as [Ha Hmono].
   pose proof (Hbounds a (or_introl eq_refl)) as Hab.
   assert (Htail : forall y, In y l -> a+1 <= y < hi).
   { intros y Hy. pose proof (Hbounds y (or_intror Hy)).
     rewrite Forall_forall in Ha. specialize (Ha y Hy). lia. }
   pose proof (IH (a+1) hi Hmono ltac:(lia) Htail).
   rewrite Zlength_cons. lia.
Qed.
Lemma block_frontier_count__large_horner : forall cs m base classes j out p upto,
 EquationClasses cs p upto classes ->
 EquationBlockRoots cs m base classes j out ->
 0 <= j < Zlength classes -> 1 <= base+Znth j classes 0 ->
 Zlength out < base+Znth j classes 0.
Proof.
 intros cs m base classes j out p upto [Hcl Hcm] [Hout Hmem] Hj Hx.
 pose proof (nth_member__large_horner classes j Hj) as Hcur.
 apply Hcm in Hcur.
 assert (Hb : forall y, In y out -> 1 <= y < base+Znth j classes 0).
 { intros y Hy. apply Hmem in Hy. destruct Hy as [Hym [Hr [Hdone | [k [Hk Heq]]]]].
   - lia.
   - pose proof (Hcl k j ltac:(lia) ltac:(lia) ltac:(lia)). lia. }
 pose proof (increasing_interval_length__large_horner out 1
   (base+Znth j classes 0) Hout Hx Hb). lia.
Qed.
Lemma class_nonneg__root_candidate_entry : forall cs p upto classes j,
 EquationClasses cs p upto classes -> 0 <= j < Zlength classes ->
 0 <= Znth j classes 0.
Proof.
 intros cs p upto classes j [_ Hmem] Hj.
 pose proof (nth_member__large_horner classes j Hj) as H.
 apply Hmem in H. lia.
Qed.
Lemma leading_suffix__root_candidate_entry : forall cs n x,
 0 <= n -> EquationSuffix cs (n-1) n x = Znth n cs 0.
Proof.
 intros cs n x Hn.
 rewrite suffix_step__modular_horner_and_rejection by lia.
 unfold EquationSuffix. rewrite sum_Z_range_empty by lia. ring.
Qed.
Lemma nth_member__block_append : forall (l : list Z) i,
  0 <= i < Zlength l -> In (Znth i l 0) l.
Proof.
  intros l i Hi. unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hi. lia.
Qed.
Lemma block_append_root__block_append : forall cs m base classes j out x,
  EquationBlockRoots cs m base classes j out ->
  mono_inc classes -> (forall r, In r classes -> 0 <= r) ->
  0 <= j < Zlength classes -> x = base + Znth j classes 0 ->
  1 <= x <= m -> EquationPolynomial cs x = 0 ->
  EquationBlockRoots cs m base classes (j+1) (out ++ [x]).
Proof.
  intros cs m base classes j out x [Hmono Hout] Hclasses Hnonneg Hj Hx Hrange Hroot.
  assert (Hjx : 0 <= Znth j classes 0).
  { apply Hnonneg. apply nth_member__block_append. exact Hj. }
  split.
  - apply (proj2 (mono_inc_iff_ind _)).
    apply (proj2 (mono_inc_ind_app _ _)). split.
    + apply (proj1 (mono_inc_iff_ind _)). exact Hmono.
    + split.
      * apply (proj1 (mono_inc_iff_ind _)). apply mono_inc_single.
      * intros a b Ha Hb. simpl in Hb. destruct Hb as [Hb|Hb]; [subst b|contradiction].
        apply Hout in Ha. destruct Ha as [_ [_ [Ha|[k [Hk Ha]]]]].
        -- lia.
        -- pose proof (Hclasses k j ltac:(lia) ltac:(lia) ltac:(lia)). lia.
  - intro y. rewrite in_app_iff. simpl. split.
    + intros [Hy|[Hy|Hy]]; [|subst y|contradiction].
      * apply Hout in Hy. destruct Hy as [Hr [Hp Ho]]. split; [exact Hr|].
        split; [exact Hp|]. destruct Ho as [Ho|[k [Hk Ho]]].
        -- left. exact Ho.
        -- right. exists k. split; [lia|exact Ho].
      * split; [exact Hrange|]. split; [exact Hroot|]. right. exists j. split; [lia|exact Hx].
    + intros [Hr [Hp Ho]]. destruct Ho as [Ho|[k [Hk Ho]]].
      * left. apply Hout. split; [exact Hr|]. split; [exact Hp|]. left. exact Ho.
      * destruct (Z_lt_dec k j) as [Hlt|Hge].
        -- left. apply Hout. split; [exact Hr|]. split; [exact Hp|].
           right. exists k. split; [lia|exact Ho].
        -- right. left. assert (k=j) by lia. subst k. lia.
Qed.
Lemma prefix_write__root_append : forall (out : list Z) c x,
  0 <= c < Zlength out ->
  sublist 0 (c+1) (replace_Znth c x out) = sublist 0 c out ++ [x].
Proof.
  intros out c x Hc.
  apply (proj2 (list_eq_ext _ _ 0)). split.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    rewrite !Zlength_sublist by (rewrite ?Zlength_replace_Znth; lia). lia.
  - intros i Hi.
    rewrite Zlength_sublist in Hi by (rewrite ?Zlength_replace_Znth; lia).
    rewrite Znth_sublist0 by lia.
    destruct (Z_lt_dec i c) as [Hlt|Hge].
    + rewrite app_Znth1 by (rewrite Zlength_sublist by lia; lia).
      rewrite Znth_sublist0 by lia.
      rewrite Znth_replace_Znth_Diff by lia. reflexivity.
    + assert (i=c) by lia. subst i.
      rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
      rewrite Zlength_sublist by lia.
      replace (c-(c-0)) with 0 by lia.
      rewrite Znth_replace_Znth_Same by lia. reflexivity.
Qed.
Lemma class_nth_bounds__enumeration_safety : forall cs p limit cl c j,
  0 <= c <= Zlength cl -> 0 <= j < c ->
  EquationClasses cs p (limit+1) (sublist 0 c cl) ->
  0 <= Znth j cl 0 <= limit.
Proof.
  intros cs p limit cl c j Hc Hj [_ Hmem].
  assert (Hin : In (Znth j (sublist 0 c cl) 0) (sublist 0 c cl)).
  { apply Znth_In_Zlength. rewrite Zlength_sublist by lia. lia. }
  apply Hmem in Hin. destruct Hin as [[Hlo Hhi] _].
  rewrite Znth_sublist in Hlo, Hhi by lia.
  replace (j+0) with j in * by lia. lia.
Qed.
