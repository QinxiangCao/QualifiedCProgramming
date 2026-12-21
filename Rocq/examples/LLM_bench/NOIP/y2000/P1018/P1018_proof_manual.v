From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Import P1018_goal.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Import P1018_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib.
Local Open Scope sac.

Local Lemma indexed_forall {A : Type} (P : A -> Prop)
    (element : Z -> A -> Assertion)
    (Hel : forall i a, element i a |-- “ P a ”) lo hi xs :
  indexed_seg element lo hi xs |-- “ Forall P xs ”.
Proof.
  revert lo. induction xs as [|a xs IH]; intros lo; simpl indexed_seg.
  - dump_pre_spatial. constructor.
  - prop_apply_p (Hel lo a). Intros_p Ha.
    prop_apply_p (IH (lo+1)). Intros_p Hxs.
    dump_pre_spatial. constructor; assumption.
Qed.

Local Lemma table_dimensions dp cubes :
  IntArray3.full dp 8 41 40 cubes |--
  “ Forall (fun rows => Zlength rows = 41 /\
    Forall (fun row => Zlength row = 40) rows) cubes ”.
Proof.
  unfold IntArray3.full, indexed_full. apply indexed_forall.
  intros i rows. unfold IntArray3.plane_at.
  set (p := IntArray3.plane_addr dp 41 40 i).
  change (IntArray2.full p 41 40 rows |-- “ Zlength rows = 41 /\ Forall (fun row => Zlength row = 40) rows ”).
  prop_apply_p (IntArray2.full_Zlength p 41 40 rows). Intros_p Hcount.
  unfold IntArray2.full, indexed_full.
  prop_apply_p (indexed_forall (fun row : list Z => Zlength row = 40)
    (IntArray2.row_at p 40) ltac:(intros; apply IntArray.full_Zlength) 0 41 rows).
  Intros_p Hwidth. dump_pre_spatial. split; assumption.
Qed.

Lemma proof_of_clear_big_entail_wit_1 : clear_big_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  sep_apply (IntArray.full_shape_to_full a 40).
  Intros l. Exists l.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  unfold sublist. simpl. constructor.
Qed.

Lemma proof_of_clear_big_entail_wit_2_split_goal_1 : clear_big_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply zero_prefix_update__buffers; auto; lia.
Qed.

Lemma proof_of_clear_big_entail_wit_2 : clear_big_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_clear_big_entail_wit_2_split_goal_1.
Qed.

Lemma proof_of_clear_big_return_wit_1 : clear_big_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a 40 l).
  Intros_p Hlen.
  Exists l. split_pure_spatial; [cancel|].
  dump_pre_spatial. assert (t=40) by lia.
  rewrite (sublist_self l t ltac:(lia)) in PreH4. exact PreH4.
Qed.

Lemma proof_of_copy_big_entail_wit_1_split_goal_1 : copy_big_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).

Qed.

Lemma proof_of_copy_big_entail_wit_1 : copy_big_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_copy_big_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_copy_big_entail_wit_2 : copy_big_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength dst 40 (replace_Znth t (Znth t input 0) l)).
  Intros_p Hdst.
  prop_apply_p (IntArray.full_Zlength src 40 input).
  Intros_p Hsrc.
  Exists (replace_Znth t (Znth t input 0) l).
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try lia.
  rewrite Zlength_replace_Znth in Hdst.
  apply copy_prefix_update__buffers; auto; lia.
Qed.

Lemma proof_of_copy_big_return_wit_1 : copy_big_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength dst 40 l).
  Intros_p Hdst.
  prop_apply_p (IntArray.full_Zlength src 40 input).
  Intros_p Hsrc.
  assert (t=40) by lia.
  rewrite (sublist_self l t ltac:(lia)), (sublist_self input t ltac:(lia)) in PreH4.
  subst l. cancel.
Qed.

Lemma proof_of_append_product_safety_wit_4_split_goal_1 : append_product_safety_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_4_split_goal_2 : append_product_safety_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_4 : append_product_safety_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_product_safety_wit_4_split_goal_1.
  - Goal_apply proof_of_append_product_safety_wit_4_split_goal_2.
Qed.

Lemma proof_of_append_product_safety_wit_5_split_goal_1 : append_product_safety_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_5_split_goal_2 : append_product_safety_wit_5_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_5 : append_product_safety_wit_5.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_product_safety_wit_5_split_goal_1.
  - Goal_apply proof_of_append_product_safety_wit_5_split_goal_2.
Qed.

Lemma proof_of_append_product_safety_wit_6_split_goal_1 : append_product_safety_wit_6_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_6_split_goal_2 : append_product_safety_wit_6_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_6 : append_product_safety_wit_6.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_product_safety_wit_6_split_goal_1.
  - Goal_apply proof_of_append_product_safety_wit_6_split_goal_2.
Qed.

Lemma proof_of_append_product_safety_wit_7_split_goal_1 : append_product_safety_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_7_split_goal_2 : append_product_safety_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic l t ltac:(assumption) ltac:(assumption)) as Hvalue.
  all: pose proof (limb_bounds__append_arithmetic fac t ltac:(assumption) ltac:(assumption)) as Hfactor.
  all: dump_pre_spatial.
  all: nia.
Qed.

Lemma proof_of_append_product_safety_wit_7 : append_product_safety_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_append_product_safety_wit_7_split_goal_1.
  - Goal_apply proof_of_append_product_safety_wit_7_split_goal_2.
Qed.

Lemma proof_of_append_product_entail_wit_1 : append_product_entail_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
prop_apply_p (IntArray.full_Zlength value 40 input). Intros_p Hlen.
Exists input. split_pure_spatial; [cancel |].
split_pures; dump_pre_spatial; auto; try lia.
change (BigValue (nil:list Z)+0=10*BigValue (nil:list Z)+digit*BigValue (nil:list Z))%Z.
rewrite empty_big__append_semantics. ring.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_1 : append_product_entail_wit_2_split_goal_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert(Hl:40<=Zlength l) by(eapply suffix_bridge__append_semantics; eauto; lia).
destruct(suffix_step__append_semantics l input t Hl PreH8 ltac:(lia) PreH15) as[He Hs].
rewrite prefix_value__append_semantics by(rewrite Zlength_replace_Znth;lia).
rewrite prefix_write__append_semantics by lia.
rewrite Znth_replace_Znth_Same by lia.
rewrite !prefix_any__append_semantics by lia.
pose proof(Z.quot_rem (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia)).
replace(t+1) with(Z.succ t) by lia. rewrite Z.pow_succ_r by lia.
rewrite He in *. nia.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_2 : append_product_entail_wit_2_split_goal_2.
Proof.
LLM_pre_process ltac:(lia || int_auto).
assert(Hl:40<=Zlength l) by(eapply suffix_bridge__append_semantics; eauto; lia).
destruct(suffix_step__append_semantics l input t Hl PreH8 ltac:(lia) PreH15) as[He Hs].
rewrite suffix_write__append_semantics by lia. exact Hs.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_3 : append_product_entail_wit_2_split_goal_3.
Proof.
LLM_pre_process ltac:(lia || int_auto).
pose proof(any_digit__append_semantics l t PreH11 PreH12 PreH2) as A.
pose proof(any_digit__append_semantics fac t PreH13 PreH14 PreH2) as B.
assert(V:0<=10*Znth t l 0+digit*Znth t fac 0+carry<=189) by nia.
pose proof(Z.rem_bound_pos (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia) ltac:(lia)) as R.
pose proof(Z.quot_rem (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia)) as D.
apply forall_write__append_semantics; auto; lia.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_4 : append_product_entail_wit_2_split_goal_4.
Proof.
LLM_pre_process ltac:(lia || int_auto).
pose proof(any_digit__append_semantics l t PreH11 PreH12 PreH2) as A.
pose proof(any_digit__append_semantics fac t PreH13 PreH14 PreH2) as B.
assert(V:0<=10*Znth t l 0+digit*Znth t fac 0+carry<=189) by nia.
pose proof(Z.rem_bound_pos (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia) ltac:(lia)) as R.
pose proof(Z.quot_rem (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia)) as D.
apply forall_write__append_semantics; auto; lia.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_5 : append_product_entail_wit_2_split_goal_5.
Proof.
LLM_pre_process ltac:(lia || int_auto).
pose proof(any_digit__append_semantics l t PreH11 PreH12 PreH2) as A.
pose proof(any_digit__append_semantics fac t PreH13 PreH14 PreH2) as B.
assert(V:0<=10*Znth t l 0+digit*Znth t fac 0+carry<=189) by nia.
pose proof(Z.rem_bound_pos (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia) ltac:(lia)) as R.
pose proof(Z.quot_rem (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia)) as D.
nia.
Qed.

Lemma proof_of_append_product_entail_wit_2_split_goal_6 : append_product_entail_wit_2_split_goal_6.
Proof.
LLM_pre_process ltac:(lia || int_auto).
pose proof(any_digit__append_semantics l t PreH11 PreH12 PreH2) as A.
pose proof(any_digit__append_semantics fac t PreH13 PreH14 PreH2) as B.
assert(V:0<=10*Znth t l 0+digit*Znth t fac 0+carry<=189) by nia.
pose proof(Z.rem_bound_pos (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia) ltac:(lia)) as R.
pose proof(Z.quot_rem (10*Znth t l 0+digit*Znth t fac 0+carry) 10 ltac:(lia)) as D.
nia.
Qed.

Lemma proof_of_append_product_entail_wit_2 : append_product_entail_wit_2.
Proof.
aggressive_pre_process.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_1.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_2.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_3.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_4.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_5.
Goal_apply proof_of_append_product_entail_wit_2_split_goal_6.
Qed.

Lemma proof_of_append_product_return_wit_1 : append_product_return_wit_1.
Proof.
LLM_pre_process ltac:(lia || int_auto).
prop_apply_p (IntArray.full_Zlength value 40 l). Intros_p Hl.
prop_apply_p (IntArray.full_Zlength factor 40 fac). Intros_p Hf.
assert(E:t=40) by lia. subst t.
rewrite !full_prefix__append_semantics in PreH16 by lia.
pose proof(prefix_bound__append_semantics l 40 PreH11 PreH12 ltac:(lia)) as B.
rewrite full_prefix__append_semantics in B by lia.
Exists l. split_pure_spatial; [cancel |].
split_pures; dump_pre_spatial; auto.
rewrite <-PreH16. rewrite Z.rem_mod_nonneg by nia. rewrite Z.mod_add by (compute; discriminate).
symmetry. apply Z.mod_small. exact B.
Qed.

Lemma proof_of_greater_big_entail_wit_1_split_goal_1 : greater_big_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite !Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_greater_big_entail_wit_1 : greater_big_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_greater_big_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_greater_big_entail_wit_2 : greater_big_entail_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a 40 la). Intros_p Hla.
  prop_apply_p (IntArray.full_Zlength b 40 lb). Intros_p Hlb.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  replace (t-1+1) with t by lia.
  eapply suffix_step__comparison; eauto; lia.
Qed.

Lemma proof_of_greater_big_return_wit_1 : greater_big_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a 40 la). Intros_p Hla.
  prop_apply_p (IntArray.full_Zlength b 40 lb). Intros_p Hlb.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  assert(He:la=lb).
  { apply (proj2(list_eq_ext _ _ 0)). split; [lia|].
    intros i Hi.
    eapply (suffix_nth__comparison la lb t i); eauto; lia. }
  rewrite He. lia.
Qed.

Lemma proof_of_greater_big_return_wit_2 : greater_big_return_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a 40 la). Intros_p Hla.
  prop_apply_p (IntArray.full_Zlength b 40 lb). Intros_p Hlb.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  assert(Hlt:BigValue la<BigValue lb).
  { eapply compare_value__comparison; eauto; lia. }
  lia.
Qed.

Lemma proof_of_greater_big_return_wit_3 : greater_big_return_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength a 40 la). Intros_p Hla.
  prop_apply_p (IntArray.full_Zlength b 40 lb). Intros_p Hlb.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  assert(Hlt:BigValue lb<BigValue la).
  { eapply (compare_value__comparison lb la t); eauto; lia. }
  lia.
Qed.

Lemma proof_of_P1018_entail_wit_1_split_goal_1 : P1018_entail_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ProductTableCleared. intros p r Hp Hr Hdone. lia.
Qed.

Lemma proof_of_P1018_entail_wit_1 : P1018_entail_wit_1.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1018_entail_wit_1_split_goal_1.
Qed.

Lemma proof_of_P1018_entail_wit_3 : P1018_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= parts < 8) by lia.
  assert (Hr : 0 <= end_ < 41) by lia.
  prop_apply_p (IntArray3.full_Zlength dp 8 41 40 cubes). Intros_p Hcube.
  Exists cubes.
  split_pure_spatial.
  - sep_apply (IntArray3.full_split_to_missing_i dp parts 8 41 40 cubes Hp).
    unfold IntArray3.plane_addr.
    match goal with
    | |- context [IntArray3.PlaneArray.full ?ptr 41 40 ?plane] =>
      sep_apply (IntArray2.full_split_to_missing_i ptr end_ 41 40 plane Hr)
    end.
    unfold IntArray2.row_addr.
    replace (dp + parts*41*40*sizeof(INT))
      with (dp + parts*(41*(40*sizeof(INT)))) by ring.
    replace ((dp + parts*(41*(40*sizeof(INT))))+end_*40*sizeof(INT))
      with ((dp + parts*(41*(40*sizeof(INT))))+
        end_*(40*sizeof(INT))+0*sizeof(INT)) by ring.
    rewrite (Znth_indep cubes parts nil inhabitant) by lia.
    change IntArray2.ElemArray.full with IntArray.full.
    match goal with
    | |- context [IntArray.full ?addr 40 (Znth end_ (Znth parts cubes inhabitant) nil)] =>
      sep_apply (IntArray.full_to_full_shape addr 40
        (Znth end_ (Znth parts cubes inhabitant) nil))
    end.
    cancel (IntArray.full digits n input).
    cancel (IntArray3.missing_i dp parts 0 8 41 40 cubes).
    cancel (IntArray2.missing_i (dp + parts*(41*(40*sizeof(INT)))) end_ 0 41 40
        (Znth parts cubes inhabitant)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; lia.
Qed.

Lemma proof_of_P1018_entail_wit_4 : P1018_entail_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= parts < 8) by lia.
  assert (Hr : 0 <= end_ < 41) by lia.
  set (plane := Znth parts cubes inhabitant) in *.
  set (ptr := dp + parts*(41*(40*sizeof(INT)))) in *.
  prop_apply_p (IntArray3.missing_i_Zlength dp parts 0 8 41 40 cubes).
  Intros_p Hcube.
  prop_apply_p (IntArray2.missing_i_Zlength ptr end_ 0 41 40 plane).
  Intros_p Hplane.
  Exists (replace_Znth parts (replace_Znth end_ out plane) cubes).
  split_pure_spatial.
  - assert (Erow : ptr + end_*(40*sizeof(INT)) + 0*sizeof(INT) =
        IntArray2.row_addr ptr 40 end_).
    { change (ptr + end_*(40*sizeof(INT)) + 0*sizeof(INT) =
              ptr + end_*40*sizeof(INT)). ring. }
    rewrite Erow.
    change (IntArray.full (IntArray2.row_addr ptr 40 end_) 40 out)
      with (IntArray2.ElemArray.full (IntArray2.row_addr ptr 40 end_) 40 out).
    sep_apply (IntArray2.missing_i_merge_to_full ptr end_ 41 40 plane out Hr).
    assert (Eptr : ptr = IntArray3.plane_addr dp 41 40 parts).
    { change (dp + parts*(41*(40*sizeof(INT))) =
              dp + parts*41*40*sizeof(INT)). ring. }
    rewrite Eptr.
    change IntArray2.full with IntArray3.PlaneArray.full.
    sep_apply (IntArray3.missing_i_merge_to_full dp parts 8 41 40 cubes
      (replace_Znth end_ out plane) Hp).
    cancel (IntArray3.full dp 8 41 40 (replace_Znth parts (replace_Znth end_ out plane) cubes)).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold ProductTableCleared in *.
    intros p r Hpi Hri Hdone.
    destruct (Z.eq_dec p parts) as [->|Hne].
    + rewrite Znth_replace_Znth_Same by lia.
      destruct (Z.eq_dec r end_) as [->|Hre].
      * rewrite Znth_replace_Znth_Same by lia. assumption.
      * rewrite Znth_replace_Znth_Diff by lia.
        unfold plane. rewrite (Znth_indep cubes parts inhabitant nil) by lia. apply PreH13; lia.
    + rewrite Znth_replace_Znth_Diff by lia. apply PreH13; lia.
Qed.

Lemma proof_of_P1018_entail_wit_5_split_goal_1 : P1018_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold ProductTableCleared in *.
  intros p r Hp Hr Hdone. apply PreH13; lia.
Qed.

Lemma proof_of_P1018_entail_wit_5 : P1018_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1018_entail_wit_5_split_goal_1.
Qed.

Lemma proof_of_P1018_entail_wit_6 : P1018_entail_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (parts = 8) by lia. subst parts.
  prop_apply_p (IntArray3.missing_i_Zlength dp 0 0 8 41 40 cubes).
  Intros_p Hcount.
  set (seed_plane := replace_Znth 0
     (replace_Znth 0 1 (Znth 0 (Znth 0 cubes inhabitant) inhabitant))
     (Znth 0 cubes inhabitant)) in *.
  set (updated := replace_Znth 0 seed_plane cubes).
  change (IntArray2.full (dp + 0 * (41 * (40 * sizeof(INT)))) 41 40 seed_plane)
    with (IntArray3.PlaneArray.full (IntArray3.plane_addr dp 41 40 0) 41 40 seed_plane).
  sep_apply (IntArray3.missing_i_merge_to_full dp 0 8 41 40 cubes seed_plane ltac:(lia)).
  fold updated.
  prop_apply_p (table_dimensions dp updated). Intros_p Hrect.
  destruct (init_seed_flatten__table_init cubes inhabitant inhabitant ltac:(lia) Hrect)
    as [Hold Eflat].
  pose proof (init_rectangular_size__table_init cubes ltac:(lia) Hold) as Hlen.
  pose proof (init_clear_rows__table_init cubes ltac:(lia) Hold PreH11) as Hzero.
  assert (Hflat_zero : Forall (eq 0) (concat (concat cubes))).
  { apply init_forall_concat__table_init, init_forall_concat__table_init. exact Hzero. }
  destruct (seed_table_progress__table_initialization input (concat (concat cubes))
     n Hlen Hflat_zero ltac:(lia)) as [Hprogress [Hlow Hhigh]].
  change (concat (concat updated) = replace_Znth 0 1 (concat (concat cubes))) in Eflat.
  rewrite <- Eflat in Hprogress, Hlow, Hhigh.
  Exists updated.
  split_pure_spatial.
  - cancel (IntArray3.full dp 8 41 40 updated). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    intros _.
    unfold updated. rewrite Znth_replace_Znth_Diff by lia.
    assert (Hplen : Zlength (Znth 1 cubes inhabitant) = 41).
    { assert (Hmem : In (Znth 1 cubes inhabitant) cubes) by
        (apply Znth_In_Zlength; lia).
      exact (proj1 (proj1 (Forall_forall _ _) Hold _ Hmem)). }
    assert (Hzeros : Forall (eq 0) (Znth 0 (Znth 1 cubes inhabitant) inhabitant)).
    { assert (Hmem : In (Znth 1 cubes inhabitant) cubes) by
        (apply Znth_In_Zlength; lia).
      pose proof (proj1 (Forall_forall _ _) Hzero _ Hmem) as Hzplane.
      apply (proj1 (Forall_forall _ _) Hzplane).
      apply Znth_In_Zlength; lia. }
    apply zero_value__candidate_frames. exact Hzeros.
Qed.

Lemma proof_of_P1018_entail_wit_7 : P1018_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (table_dimensions dp cubes). Intros_p Hrect.
  prop_apply_p (IntArray3.full_Zlength dp 8 41 40 cubes). Intros_p Hcount.
  assert (Hblock : forall p r, 0 <= p < 8 -> 0 <= r < 41 ->
    sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cubes)) =
    Znth r (Znth p cubes inhabitant) inhabitant).
  { intros p r Hp Hr. apply p1018_progress_flat_block__table_exits; try assumption; lia. }
  match goal with H : ProductTableProgress _ _ _ _ _ |- _ =>
    destruct H as [Hdone Hfuture]
  end.
  Exists cubes.
  split_pure_spatial.
  - cancel (IntArray3.full dp 8 41 40 cubes). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + split.
      * intros p e Hp He Hen Hnew.
        destruct (Z_lt_dec p pieces) as [Hbefore|Hbefore].
        { apply Hdone; lia. }
        assert (p = pieces) by lia. subst p.
        assert (Hflat : BigValue (sublist ((pieces*41+e)*40)
          ((pieces*41+e)*40+40) (concat (concat cubes))) = 0).
        { destruct (Z.eq_dec e 0) as [->|Hpos].
          - rewrite Hblock by lia. apply PreH14. lia.
          - apply Hfuture; lia. }
        rewrite Hflat. apply prefix_empty__table_entries; lia.
      * intros p e Hp He Hnew. apply Hfuture; lia.
    + intros Hpn. rewrite <- Hblock by lia. apply Hfuture; lia.
Qed.

Lemma proof_of_P1018_entail_wit_8_split_goal_1 : P1018_entail_wit_8_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite PreH16 by lia.
  unfold CutMaximum, max_value_of_subset, max_object_of_subset.
  exists 0. split; [split|reflexivity].
  - left. reflexivity.
  - intros b [->|[j [Hj _]]]; lia.
Qed.

Lemma proof_of_P1018_entail_wit_8 : P1018_entail_wit_8.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1018_entail_wit_8_split_goal_1.
Qed.

Lemma proof_of_P1018_entail_wit_9 : P1018_entail_wit_9.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= pieces - 1 < 8) by lia.
  assert (Hr : 0 <= cut < 41) by lia.
  sep_apply (IntArray3.full_split_to_missing_i dp (pieces-1) 8 41 40 cubes Hp).
  unfold IntArray3.plane_addr.
  match goal with
  | |- context [IntArray3.PlaneArray.full ?ptr 41 40 ?plane] =>
    sep_apply (IntArray2.full_split_to_missing_i ptr cut 41 40 plane Hr)
  end.
  unfold IntArray2.row_addr.
  replace (dp + (pieces-1) * 41 * 40 * sizeof(INT))
    with (dp + (pieces-1) * (41 * (40 * sizeof(INT)))) in *
    by ring.
  replace ((dp + (pieces-1) * (41 * (40 * sizeof(INT)))) + cut * 40 * sizeof(INT))
    with ((dp + (pieces-1) * (41 * (40 * sizeof(INT)))) +
          cut * (40 * sizeof(INT)) + 0 * sizeof(INT)) in *
    by ring.
  prop_apply_p (IntArray3.missing_i_Zlength dp (pieces-1) 0 8 41 40 cubes).
  Intros_p Hcube.
  match goal with
  | |- context [IntArray2.missing_i ?ptr cut 0 41 40 ?plane] =>
    prop_apply_p (IntArray2.missing_i_Zlength ptr cut 0 41 40 plane)
  end.
  Intros_p Hplane.
  assert (Eplane : Znth (pieces-1) cubes [] = Znth (pieces-1) cubes inhabitant)
    by (apply Znth_indep; lia).
  assert (Erow : Znth cut (Znth (pieces-1) cubes []) [] =
                 Znth cut (Znth (pieces-1) cubes inhabitant) inhabitant)
    by (rewrite Eplane; apply Znth_indep; rewrite <- Eplane; lia).
  rewrite Erow, Eplane in *.
  Exists cubes out.
  split_pure_spatial.
  - change IntArray2.ElemArray.full with IntArray.full.
    normalize_ptr_size.
    cancel (IntArray.full digits n input).
    cancel (IntArray.full candidate 40 out).
    cancel (IntArray3.missing_i dp (pieces-1) 0 8 41 40 cubes).
    cancel (IntArray2.missing_i
      (dp + (pieces-1)*(41*(40*sizeof(INT)))) cut 0 41 40
      (Znth (pieces-1) cubes inhabitant)).
    try reflexivity.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + apply Forall_forall; intros x Hx.
      match goal with H : Forall (Z.eq 0) out |- _ =>
        pose proof (proj1 (Forall_forall _ _) H x Hx) as E
      end; change (0 = x) in E; subst x; vm_compute; congruence.
    + apply Forall_forall; intros x Hx.
      match goal with H : Forall (Z.eq 0) out |- _ =>
        pose proof (proj1 (Forall_forall _ _) H x Hx) as E
      end; change (0 = x) in E; subst x; vm_compute; congruence.
    + eapply cube_row_forall__candidate; [lia | lia | assumption].
    + eapply cube_row_forall__candidate; [lia | lia | assumption].
    + rewrite zero_value__candidate_frames by assumption.
      rewrite empty_slice__candidate_frames; ring.
Qed.

Lemma proof_of_P1018_entail_wit_10 : P1018_entail_wit_10.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  Exists cubes out.
  split_pure_spatial.
  - cancel (IntArray.full candidate 40 out).
    cancel (IntArray.full digits n input).
    cancel (IntArray3.missing_i dp (pieces-1) 0 8 41 40 cubes).
    cancel (IntArray2.missing_i
      (dp + (pieces-1)*(41*(40*sizeof(INT)))) cut 0 41 40
      (Znth (pieces-1) cubes inhabitant)).
    try reflexivity.

  - split_pures; try (solve [dump_pre_spatial; assumption || lia]).
    assert (Hp : 0 <= pieces-1 < 8) by lia.
    assert (Hr : 0 <= cut < 41) by lia.
    prop_apply_p (IntArray3.missing_i_Zlength dp (pieces-1) 0 8 41 40 cubes).
    Intros_p Hcube.
    set (plane := Znth (pieces-1) cubes inhabitant) in *.
    set (row := Znth cut plane inhabitant) in *.
    set (plane_ptr := dp + (pieces-1) * (41 * (40 * sizeof(INT)))) in *.
    prop_apply_p (IntArray2.missing_i_Zlength plane_ptr cut 0 41 40 plane).
    Intros_p Hplane.
    assert (Hrow_index : 0 <= cut < Zlength plane) by lia.
    assert (Hplane_index : 0 <= pieces-1 < Zlength cubes) by lia.
    try subst factor.
    assert (Eaddr :
      plane_ptr + cut * (40 * sizeof(INT)) + 0 * sizeof(INT) =
      IntArray2.row_addr plane_ptr 40 cut).
    { change (plane_ptr + cut * (40 * sizeof(INT)) + 0 * sizeof(INT) =
              plane_ptr + cut * 40 * sizeof(INT)). ring. }
    try rewrite Eaddr.
    change (IntArray.full (IntArray2.row_addr plane_ptr 40 cut) 40 row)
      with (IntArray2.ElemArray.full (IntArray2.row_addr plane_ptr 40 cut) 40 row).
    sep_apply (IntArray2.missing_i_merge_to_full plane_ptr cut 41 40 plane row Hr).
    assert (Erow : replace_Znth cut row plane = plane).
    { unfold row. rewrite (Znth_indep plane cut inhabitant nil) by lia.
      apply replace_Znth_Znth; lia. }
    rewrite Erow.
    assert (Eptr : plane_ptr = IntArray3.plane_addr dp 41 40 (pieces-1)).
    { change (dp + (pieces-1)*(41*(40*sizeof(INT))) =
              dp + (pieces-1)*41*40*sizeof(INT)). ring. }
    rewrite Eptr.
    change IntArray2.full with IntArray3.PlaneArray.full.
    sep_apply (IntArray3.missing_i_merge_to_full dp (pieces-1) 8 41 40 cubes plane Hp).
    assert (Eplane : replace_Znth (pieces-1) plane cubes = cubes).
    { unfold plane. rewrite (Znth_indep cubes (pieces-1) inhabitant nil) by lia.
      apply replace_Znth_Znth; lia. }
    rewrite Eplane.
    prop_apply_p (table_dimensions dp cubes). Intros_p Hrect.
    prop_apply_p (IntArray.full_Zlength digits n input). Intros_p Hinput.
    dump_pre_spatial.
    assert (Eblock :
      sublist (((pieces-1)*41+cut)*40) (((pieces-1)*41+cut)*40+40)
        (concat (concat cubes)) = row).
    { unfold row, plane. apply cube_row_block__candidate; assumption. }
    assert (Hmax : PrefixMaximum input (pieces-1) cut (BigValue row)).
    { rewrite <- Eblock.
      match goal with H : ProductTableProgress _ _ _ _ _ |- _ =>
        apply (proj1 H); lia
      end. }
    assert (Hdigits : Forall (fun x => 0 <= x <= 9) input).
    { apply Forall_forall; intros x Hx; split.
      - match goal with H : Forall (Z.le 0) input |- _ =>
          exact (proj1 (Forall_forall _ _) H x Hx)
        end.
      - apply Z.ge_le.
        match goal with H : Forall (Z.ge 9) input |- _ =>
          exact (proj1 (Forall_forall _ _) H x Hx)
        end. }
    pose proof (candidate_no_truncation__candidate_step input (pieces-1) cut s
       (BigValue row) Hdigits ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hmax) as Hbound.
    rewrite (decimal_slice_append__candidate_step input cut s) by lia.
    match goal with H : BigValue out = _ |- _ => rewrite H end.
    match goal with H : BigValue acc = _ |- _ => rewrite H end.
    rewrite Z.rem_small by
      (rewrite (decimal_slice_append__candidate_step input cut s) in Hbound by lia; nia).
    ring.
Qed.

Lemma proof_of_P1018_entail_wit_11 : P1018_entail_wit_11.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hend : s = endpoint) by lia. subst s.
  assert (Hprev : 0 <= pieces-1 < 8) by lia.
  assert (Hp : 0 <= pieces < 8) by lia.
  assert (Hcut : 0 <= cut < 41) by lia.
  assert (He : 0 <= endpoint < 41) by lia.
  prop_apply_p (IntArray3.missing_i_Zlength dp (pieces-1) 0 8 41 40 cubes).
  Intros_p Hcubes.
  prop_apply_p (IntArray2.missing_i_Zlength
    (dp + (pieces-1)*(41*(40*sizeof(INT)))) cut 0 41 40
    (Znth (pieces-1) cubes (@inhabitant _ H0))).
  Intros_p Hprevlen.
  assert (Hprevplane : Znth (pieces-1) cubes (@inhabitant _ H0) =
    Znth (pieces-1) cubes nil) by (apply Znth_indep; lia).
  assert (Hprevrow : Znth cut (Znth (pieces-1) cubes nil) (@inhabitant _ H1) =
    Znth cut (Znth (pieces-1) cubes nil) nil) by (apply Znth_indep; rewrite <- Hprevplane; lia).
  rewrite Hprevplane, Hprevrow.
  assert (Hpa : dp + (pieces-1)*(41*(40*sizeof(INT))) =
    IntArray3.plane_addr dp 41 40 (pieces-1)).
  { unfold IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  assert (Hfa : factor = IntArray2.row_addr (IntArray3.plane_addr dp 41 40 (pieces-1)) 40 cut).
  { rewrite PreH12. unfold IntArray2.row_addr, IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  assert (Hca : dp + pieces*(41*(40*sizeof(INT))) = IntArray3.plane_addr dp 41 40 pieces).
  { unfold IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  rewrite Hfa, Hpa.
  pose proof (IntArray2.missing_i_merge_to_full (IntArray3.plane_addr dp 41 40 (pieces-1))
    cut 41 40 (Znth (pieces-1) cubes nil) (Znth cut (Znth (pieces-1) cubes nil) nil) Hcut) as Hmerge2.
  change IntArray2.ElemArray.full with IntArray.full in Hmerge2.
  sep_apply_l_atomic Hmerge2.
  rewrite replace_Znth_Znth.
  pose proof (IntArray3.missing_i_merge_to_full dp (pieces-1) 8 41 40 cubes
    (Znth (pieces-1) cubes nil) Hprev) as Hmerge3.
  change IntArray3.PlaneArray.full with IntArray2.full in Hmerge3.
  sep_apply_l_atomic Hmerge3.
  rewrite replace_Znth_Znth.
  pose proof (IntArray3.full_split_to_missing_i dp pieces 8 41 40 cubes Hp) as Hsplit3.
  change IntArray3.PlaneArray.full with IntArray2.full in Hsplit3.
  sep_apply_l_atomic Hsplit3.
  prop_apply_p (IntArray2.full_Zlength (IntArray3.plane_addr dp 41 40 pieces) 41 40
    (Znth pieces cubes nil)).
  Intros_p Hplanewidth.
  pose proof (IntArray2.full_split_to_missing_i (IntArray3.plane_addr dp 41 40 pieces)
    endpoint 41 40 (Znth pieces cubes nil) He) as Hsplit2.
  change IntArray2.ElemArray.full with IntArray.full in Hsplit2.
  sep_apply_l_atomic Hsplit2.
  prop_apply_p (IntArray.full_Zlength (IntArray2.row_addr (IntArray3.plane_addr dp 41 40 pieces)
    40 endpoint) 40 (Znth endpoint (Znth pieces cubes nil) nil)).
  Intros_p Hrowwidth.
  assert (Hplane : Znth pieces cubes (@inhabitant _ H0) =
    Znth pieces cubes nil) by (apply Znth_indep; lia).
  assert (Hrow : Znth endpoint (Znth pieces cubes nil) (@inhabitant _ H1) =
    Znth endpoint (Znth pieces cubes nil) nil) by (apply Znth_indep; lia).
  assert (Hbest : best = IntArray2.row_addr (IntArray3.plane_addr dp 41 40 pieces) 40 endpoint).
  { rewrite PreH11. unfold IntArray2.row_addr, IntArray3.plane_addr.
    unfold StoreIntAsElement.sizeA. ring. }
  Exists cubes acc.
  split_pure_spatial.
  - rewrite Hbest, Hplane, Hrow.
    rewrite Hca.
    sepcon_assoc_change.
    cancel (IntArray.full digits n input).
    cancel (IntArray3.missing_i dp pieces 0 8 41 40 cubes).
    cancel (IntArray2.missing_i (IntArray3.plane_addr dp 41 40 pieces)
      endpoint 0 41 40 (Znth pieces cubes nil)).
    cancel (IntArray.full (IntArray2.row_addr (IntArray3.plane_addr dp 41 40 pieces)
      40 endpoint) 40 (Znth endpoint (Znth pieces cubes nil) nil)).
    cancel.
  - split_pures; dump_pre_spatial;
      rewrite ?Hprevplane, ?Hprevrow, ?Hplane, ?Hrow in *; try assumption; try lia.
Qed.

Lemma proof_of_P1018_entail_wit_14_1 : P1018_entail_wit_14_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= pieces < 8) by lia.
  assert (He : 0 <= endpoint < 41) by lia.
  assert (Hprev : 0 <= pieces-1 < 8) by lia.
  assert (Hcut : 0 <= cut < 41) by lia.
  assert (Hpa : dp + pieces*(41*(40*sizeof(INT))) = IntArray3.plane_addr dp 41 40 pieces).
  { unfold IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  assert (Hba : best = IntArray2.row_addr (IntArray3.plane_addr dp 41 40 pieces) 40 endpoint).
  { rewrite PreH13. unfold IntArray2.row_addr, IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  set (plane := Znth pieces cubes (@inhabitant _ H0)) in *.
  set (oldRow := Znth endpoint plane (@inhabitant _ H1)) in *.
  rewrite Hba, Hpa.
  prop_apply_p (IntArray.full_Zlength candidate 40 acc).
  Intros_p HaccWidth.
  pose proof (IntArray2.missing_i_merge_to_full (IntArray3.plane_addr dp 41 40 pieces)
    endpoint 41 40 plane acc He) as Hmerge2.
  change IntArray2.ElemArray.full with IntArray.full in Hmerge2.
  sep_apply_l_atomic Hmerge2.

  pose proof (IntArray3.missing_i_merge_to_full dp pieces 8 41 40 cubes
    (replace_Znth endpoint acc plane) Hp) as Hmerge3.
  change IntArray3.PlaneArray.full with IntArray2.full in Hmerge3.
  sep_apply_l_atomic Hmerge3.
  set (updated := replace_Znth pieces (replace_Znth endpoint acc plane) cubes) in *.
  assert (Hshape : forall (x:Z) (cubes:list (list (list Z))) (pd:list (list Z)) (rd:list Z),
    IntArray3.full x 8 41 40 cubes |--
      “ (Zlength cubes = 8 /\
         (forall p, 0 <= p < 8 -> Zlength (Znth p cubes pd) = 41) /\
         (forall p e, 0 <= p < 8 -> 0 <= e < 41 -> Zlength (Znth e (Znth p cubes pd) rd) = 40)) ”).
  { intros x planes pd rd.
    unfold derivable1, coq_prop. intros m Hresource.
    assert (Htotal : Zlength planes = 8).
    { exact (IntArray3.full_Zlength x 8 41 40 planes m Hresource). }
    assert (Hplane : forall p, 0 <= p < 8 ->
        exists pm, IntArray2.full (IntArray3.plane_addr x 41 40 p) 41 40 (Znth p planes pd) pm).
    { intros p HplaneIndex.
      pose proof (IntArray3.full_split_to_missing_i x p 8 41 40 planes HplaneIndex m Hresource) as Hsplit.
      unfold sepcon in Hsplit.
      destruct Hsplit as [pm [rest [_ [Hown _]]]].
      exists pm. rewrite (Znth_indep planes p pd nil) by lia. exact Hown. }
    split; [exact Htotal|]. split.
    - intros p HplaneIndex. destruct (Hplane p HplaneIndex) as [pm Hown].
      exact (IntArray2.full_Zlength (IntArray3.plane_addr x 41 40 p) 41 40
        (Znth p planes pd) pm Hown).
    - intros p e HplaneIndex HrowIndex. destruct (Hplane p HplaneIndex) as [pm Hown].
      pose proof (IntArray2.full_Zlength (IntArray3.plane_addr x 41 40 p) 41 40
        (Znth p planes pd) pm Hown) as Hwidth.
      change (Zlength (Znth p planes pd) = 41) in Hwidth.
      pose proof (IntArray2.full_split_to_missing_i (IntArray3.plane_addr x 41 40 p) e
        41 40 (Znth p planes pd) HrowIndex pm Hown) as Hsplit.
      unfold sepcon in Hsplit. destruct Hsplit as [rm [rest [_ [Hrow _]]]].
      rewrite (Znth_indep (Znth p planes pd) e rd nil) by lia.
      exact (IntArray.full_Zlength
        (IntArray2.row_addr (IntArray3.plane_addr x 41 40 p) 40 e)
        40 (Znth e (Znth p planes pd) nil) rm Hrow).
  }
  prop_apply_p (Hshape dp updated (@inhabitant _ H0) (@inhabitant _ H1)).
  Intros_p Hdimensions.
  destruct Hdimensions as [Hcubes [Hplanes Hrows]].
  destruct (p1018_recover_old_shape__cut_update cubes pieces endpoint acc
    (@inhabitant _ H0) (@inhabitant _ H1) Hp He PreH24 Hcubes Hplanes Hrows)
    as [HoldWidth [HoldPlanes HoldRows]].
  destruct (p1018_rectangular_flat_block__cut_update cubes pieces endpoint
    (@inhabitant _ H0) (@inhabitant _ H1) HoldWidth HoldPlanes HoldRows Hp He)
    as [HflatLength [HbestBlock Hsplice]].
  destruct (p1018_rectangular_flat_block__cut_update cubes (pieces-1) cut
    (@inhabitant _ H0) (@inhabitant _ H1) HoldWidth HoldPlanes HoldRows Hprev Hcut)
    as [_ [HfactorBlock _]].
  destruct (p1018_rectangular_flat_block__cut_update updated pieces endpoint
    (@inhabitant _ H0) (@inhabitant _ H1) Hcubes Hplanes Hrows Hp He)
    as [_ [HnewBestBlock _]].
  fold plane in HbestBlock, Hsplice. fold oldRow in HbestBlock.
  set (off := (pieces*41+endpoint)*40) in *.
  assert (HpreWidth : Zlength (sublist 0 off (concat (concat cubes))) = off)
    by (rewrite Zlength_sublist0; unfold off; lia).
  assert (HpostWidth : Zlength (sublist (off+40) 13120 (concat (concat cubes))) = 13120-off-40)
    by (rewrite Zlength_sublist; unfold off; lia).
  assert (Hmax : BigValue acc = Z.max (BigValue (sublist off (off+40) (concat (concat cubes)))) (BigValue acc)).
  { rewrite HbestBlock, Z.max_r by lia. reflexivity. }
  rewrite <- HbestBlock in PreH23. rewrite <- HfactorBlock in PreH25.
  pose proof (update_state__cut_update input (concat (concat cubes)) acc n pieces endpoint cut
    (BigValue acc) ltac:(lia) ltac:(lia) ltac:(lia) HpreWidth HaccWidth HpostWidth PreH10 PreH11
    PreH20 PreH21 PreH22 PreH23 PreH25 Hmax) as Hresult.
  specialize (Hsplice acc). fold updated in Hsplice.
  cbn zeta in Hresult. fold off in Hresult.
  rewrite <- Hsplice in Hresult.
  destruct Hresult as [HresultLo [HresultHi [Hprogress Hoptimal]]].
  rewrite HnewBestBlock in Hoptimal.
  Exists updated.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_full_shape candidate 40 acc).
    sepcon_assoc_change.
    cancel (IntArray.full digits n input).
    cancel (IntArray3.full dp 8 41 40 updated).
    cancel (IntArray.full_shape candidate 40).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_P1018_entail_wit_14_2 : P1018_entail_wit_14_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= pieces < 8) by lia.
  assert (He : 0 <= endpoint < 41) by lia.
  assert (Hprev : 0 <= pieces-1 < 8) by lia.
  assert (Hcut : 0 <= cut < 41) by lia.
  assert (Hpa : dp + pieces*(41*(40*sizeof(INT))) = IntArray3.plane_addr dp 41 40 pieces).
  { unfold IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  assert (Hba : best = IntArray2.row_addr (IntArray3.plane_addr dp 41 40 pieces) 40 endpoint).
  { rewrite PreH13. unfold IntArray2.row_addr, IntArray3.plane_addr, StoreIntAsElement.sizeA. ring. }
  set (plane := Znth pieces cubes (@inhabitant _ H0)) in *.
  set (oldRow := Znth endpoint plane (@inhabitant _ H1)) in *.
  rewrite Hba, Hpa.
  prop_apply_p (IntArray.full_Zlength candidate 40 acc).
  Intros_p HaccWidth.
  pose proof (IntArray2.missing_i_merge_to_full (IntArray3.plane_addr dp 41 40 pieces)
    endpoint 41 40 plane oldRow He) as Hmerge2.
  change IntArray2.ElemArray.full with IntArray.full in Hmerge2.
  sep_apply_l_atomic Hmerge2.
  unfold oldRow. rewrite replace_Znth_Znth.
  pose proof (IntArray3.missing_i_merge_to_full dp pieces 8 41 40 cubes
    plane Hp) as Hmerge3.
  change IntArray3.PlaneArray.full with IntArray2.full in Hmerge3.
  sep_apply_l_atomic Hmerge3.
  unfold plane. rewrite replace_Znth_Znth.
  assert (Hshape : forall (x:Z) (cubes:list (list (list Z))) (pd:list (list Z)) (rd:list Z),
    IntArray3.full x 8 41 40 cubes |--
      “ (Zlength cubes = 8 /\
         (forall p, 0 <= p < 8 -> Zlength (Znth p cubes pd) = 41) /\
         (forall p e, 0 <= p < 8 -> 0 <= e < 41 -> Zlength (Znth e (Znth p cubes pd) rd) = 40)) ”).
  { intros x planes pd rd.
    unfold derivable1, coq_prop. intros m Hresource.
    assert (Htotal : Zlength planes = 8).
    { exact (IntArray3.full_Zlength x 8 41 40 planes m Hresource). }
    assert (Hplane : forall p, 0 <= p < 8 ->
        exists pm, IntArray2.full (IntArray3.plane_addr x 41 40 p) 41 40 (Znth p planes pd) pm).
    { intros p HplaneIndex.
      pose proof (IntArray3.full_split_to_missing_i x p 8 41 40 planes HplaneIndex m Hresource) as Hsplit.
      unfold sepcon in Hsplit.
      destruct Hsplit as [pm [rest [_ [Hown _]]]].
      exists pm. rewrite (Znth_indep planes p pd nil) by lia. exact Hown. }
    split; [exact Htotal|]. split.
    - intros p HplaneIndex. destruct (Hplane p HplaneIndex) as [pm Hown].
      exact (IntArray2.full_Zlength (IntArray3.plane_addr x 41 40 p) 41 40
        (Znth p planes pd) pm Hown).
    - intros p e HplaneIndex HrowIndex. destruct (Hplane p HplaneIndex) as [pm Hown].
      pose proof (IntArray2.full_Zlength (IntArray3.plane_addr x 41 40 p) 41 40
        (Znth p planes pd) pm Hown) as Hwidth.
      change (Zlength (Znth p planes pd) = 41) in Hwidth.
      pose proof (IntArray2.full_split_to_missing_i (IntArray3.plane_addr x 41 40 p) e
        41 40 (Znth p planes pd) HrowIndex pm Hown) as Hsplit.
      unfold sepcon in Hsplit. destruct Hsplit as [rm [rest [_ [Hrow _]]]].
      rewrite (Znth_indep (Znth p planes pd) e rd nil) by lia.
      exact (IntArray.full_Zlength
        (IntArray2.row_addr (IntArray3.plane_addr x 41 40 p) 40 e)
        40 (Znth e (Znth p planes pd) nil) rm Hrow).
  }
  prop_apply_p (Hshape dp cubes (@inhabitant _ H0) (@inhabitant _ H1)).
  Intros_p Hdimensions.
  destruct Hdimensions as [Hcubes [Hplanes Hrows]].
  destruct (p1018_rectangular_flat_block__cut_update cubes (pieces-1) cut
    (@inhabitant _ H0) (@inhabitant _ H1) Hcubes Hplanes Hrows Hprev Hcut)
    as [_ [HfactorBlock _]].
  rewrite <- HfactorBlock in PreH25.
  pose proof (cut_max_extend__cut_update input (concat (concat cubes)) pieces endpoint cut
    (BigValue oldRow) (BigValue acc) ltac:(lia) PreH23 PreH25) as Hoptimal.
  rewrite Z.max_l in Hoptimal by lia.
  Exists cubes.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_full_shape candidate 40 acc).
    sepcon_assoc_change.
    cancel (IntArray.full digits n input).
    cancel (IntArray3.full dp 8 41 40 cubes).
    cancel (IntArray.full_shape candidate 40).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_P1018_entail_wit_15 : P1018_entail_wit_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (cut = endpoint) by lia. subst cut.
  assert (Hprogress : ProductTableProgress input (concat (concat cubes))
    n pieces endpoint) by assumption.
  prop_apply_p (table_dimensions dp cubes). Intros_p Hrect.
  prop_apply_p (IntArray3.full_Zlength dp 8 41 40 cubes). Intros_p Hcount.
  assert (Hblock : forall p r, 0 <= p < 8 -> 0 <= r < 41 ->
    sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cubes)) =
    Znth r (Znth p cubes inhabitant) inhabitant).
  { intros p r Hp Hr. apply p1018_progress_flat_block__table_exits; try assumption; lia. }
  match goal with H : ProductTableProgress _ _ _ _ _ |- _ =>
    destruct H as [Hdone Hfuture]
  end.
  Exists cubes.
  split_pure_spatial.
  - cancel (IntArray3.full dp 8 41 40 cubes). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + split.
      * intros p e Hp He Hen Hnew.
        destruct (Z.eq_dec p pieces) as [->|Hneq].
        { destruct (Z.eq_dec e endpoint) as [->|Hne].
          - rewrite Hblock by lia.
            eapply completed_cut_prefix__table_exits; try eassumption; lia.
          - apply Hdone; lia. }
        apply Hdone; lia.
      * intros p e Hp He Hnew. apply Hfuture; lia.
    + intros Hnext. rewrite <- Hblock by lia. apply Hfuture; lia.
Qed.

Lemma proof_of_P1018_entail_wit_16 : P1018_entail_wit_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (table_dimensions dp cubes). Intros_p Hrect.
  prop_apply_p (IntArray3.full_Zlength dp 8 41 40 cubes). Intros_p Hcount.
  assert (Hblock : forall p r, 0 <= p < 8 -> 0 <= r < 41 ->
    sublist ((p*41+r)*40) ((p*41+r)*40+40) (concat (concat cubes)) =
    Znth r (Znth p cubes inhabitant) inhabitant).
  { intros p r Hp Hr. apply p1018_progress_flat_block__table_exits; try assumption; lia. }
  match goal with H : ProductTableProgress _ _ _ _ _ |- _ =>
    destruct H as [Hdone Hfuture]
  end.
  Exists cubes.
  split_pure_spatial.
  - cancel (IntArray3.full dp 8 41 40 cubes). cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + split.
      * intros p e Hp He Hen Hnew. apply Hdone; lia.
      * intros p e Hp He Hnew. apply Hfuture; lia.
    + intros Hnext. rewrite <- Hblock by lia. apply Hfuture; lia.
Qed.

Lemma proof_of_P1018_entail_wit_17 : P1018_entail_wit_17.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= k+1 < 8) by lia.
  assert (Hr : 0 <= n < 41) by lia.
  prop_apply_p (IntArray3.full_Zlength dp 8 41 40 cubes). Intros_p Hcount.
  prop_apply_p (IntArray.full_Zlength digits n input). Intros_p Hinput.
  Exists cubes.
  split_pure_spatial.
  - sep_apply (IntArray3.full_split_to_missing_i dp (k+1) 8 41 40 cubes Hp).
    unfold IntArray3.plane_addr.
    match goal with
    | |- context [IntArray3.PlaneArray.full ?ptr 41 40 ?plane] =>
      sep_apply (IntArray2.full_split_to_missing_i ptr n 41 40 plane Hr)
    end.
    unfold IntArray2.row_addr.
    replace (dp + (k+1)*41*40*sizeof(INT))
      with (dp + (k+1)*(41*(40*sizeof(INT)))) by ring.
    replace ((dp + (k+1)*(41*(40*sizeof(INT))))+n*40*sizeof(INT))
      with ((dp + (k+1)*(41*(40*sizeof(INT))))+
        n*(40*sizeof(INT))+0*sizeof(INT)) by ring.
    prop_apply_p (IntArray2.missing_i_Zlength
      (dp + (k+1)*(41*(40*sizeof(INT)))) n 0 41 40 (Znth (k+1) cubes nil)).
    Intros_p Hplane.
    assert (Eplane : Znth (k+1) cubes nil = Znth (k+1) cubes inhabitant)
      by (apply Znth_indep; lia).
    assert (Erow : Znth n (Znth (k+1) cubes nil) nil =
                   Znth n (Znth (k+1) cubes inhabitant) inhabitant)
      by (rewrite Eplane; apply Znth_indep; rewrite <- Eplane; lia).
    rewrite Erow, Eplane.
    change IntArray2.ElemArray.full with IntArray.full.
    cancel (IntArray.full digits n input).
    cancel (IntArray3.missing_i dp (k+1) 0 8 41 40 cubes).
    cancel (IntArray2.missing_i
      (dp + (k+1)*(41*(40*sizeof(INT)))) n 0 41 40
      (Znth (k+1) cubes inhabitant)).
    cancel.
  - split_pures; try (solve [dump_pre_spatial; assumption || lia]).
    prop_apply_p (table_dimensions dp cubes). Intros_p Hrect.
    dump_pre_spatial.
    apply prefix_maximum_attained__final_result; try lia.
    + apply Forall_forall; intros x Hx; split.
      * exact (proj1 (Forall_forall _ _) PreH7 x Hx).
      * apply Z.ge_le. exact (proj1 (Forall_forall _ _) PreH8 x Hx).
    + rewrite <- (p1018_result_flat_block__final_result cubes (k+1) n
          inhabitant inhabitant Hrect) by lia.
      apply (proj1 PreH13); lia.
Qed.

Lemma proof_of_P1018_return_wit_1 : P1018_return_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hp : 0 <= k+1 < 8) by lia.
  assert (Hr : 0 <= n < 41) by lia.
  set (plane := Znth (k+1) cubes inhabitant) in *.
  set (row := Znth n plane inhabitant) in *.
  set (ptr := dp + (k+1)*(41*(40*sizeof(INT)))) in *.
  prop_apply_p (IntArray3.missing_i_Zlength dp (k+1) 0 8 41 40 cubes).
  Intros_p Hcube.
  prop_apply_p (IntArray2.missing_i_Zlength ptr n 0 41 40 plane).
  Intros_p Hplane.
  Exists row cubes.
  split_pure_spatial.
  - assert (Eaddr : ptr + n*(40*sizeof(INT)) + 0*sizeof(INT) =
        IntArray2.row_addr ptr 40 n).
    { change (ptr + n*(40*sizeof(INT)) + 0*sizeof(INT) =
              ptr + n*40*sizeof(INT)). ring. }
    rewrite Eaddr.
    change (IntArray.full (IntArray2.row_addr ptr 40 n) 40 row)
      with (IntArray2.ElemArray.full (IntArray2.row_addr ptr 40 n) 40 row).
    sep_apply (IntArray2.missing_i_merge_to_full ptr n 41 40 plane row Hr).
    assert (Erow : replace_Znth n row plane = plane).
    { unfold row. rewrite (Znth_indep plane n inhabitant nil) by lia.
      apply replace_Znth_Znth; lia. }
    rewrite Erow.
    assert (Eptr : ptr = IntArray3.plane_addr dp 41 40 (k+1)).
    { change (dp + (k+1)*(41*(40*sizeof(INT))) =
              dp + (k+1)*41*40*sizeof(INT)). ring. }
    rewrite Eptr.
    change IntArray2.full with IntArray3.PlaneArray.full.
    sep_apply (IntArray3.missing_i_merge_to_full dp (k+1) 8 41 40 cubes plane Hp).
    assert (Eplane : replace_Znth (k+1) plane cubes = cubes).
    { unfold plane. rewrite (Znth_indep cubes (k+1) inhabitant nil) by lia.
      apply replace_Znth_Znth; lia. }
    rewrite Eplane.
    cancel (IntArray3.full dp 8 41 40 cubes).
    cancel.
  - split_pures; dump_pre_spatial; try assumption.
    all: unfold row, plane; unfold plane in Hplane;
      apply (result_digit_membership__final_result _ cubes (k+1) n
        inhabitant inhabitant); [lia | lia | assumption].
Qed.

Lemma proof_of_P1018_partial_solve_wit_5_pure_split_goal_1 : P1018_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic input s ltac:(assumption) ltac:(assumption)) as Hdigit.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_P1018_partial_solve_wit_5_pure_split_goal_2 : P1018_partial_solve_wit_5_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: pose proof (limb_bounds__append_arithmetic input s ltac:(assumption) ltac:(assumption)) as Hdigit.
  all: dump_pre_spatial; lia.
Qed.

Lemma proof_of_P1018_partial_solve_wit_5_pure : P1018_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1018_partial_solve_wit_5_pure_split_goal_1.
  - Goal_apply proof_of_P1018_partial_solve_wit_5_pure_split_goal_2.
Qed.

Lemma proof_of_P1018_partial_solve_wit_6_pure : P1018_partial_solve_wit_6_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray3.missing_i_Zlength dp pieces 0 8 41 40 cubes).
  Intros_p Hcube.
  prop_apply_p (IntArray2.missing_i_Zlength
    (dp + pieces * (41 * (40 * sizeof(INT)))) endpoint 0 41 40
    (Znth pieces cubes inhabitant)).
  Intros_p Hplane.
  split_pures; dump_pre_spatial; try assumption.
  all: eapply cube_row_forall__candidate; [lia | lia | assumption].
Qed.

