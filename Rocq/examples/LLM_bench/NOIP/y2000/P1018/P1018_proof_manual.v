From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Import P1018_goal.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1018 Require Import P1018_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1018.P1018_lib.
Local Open Scope sac.

Lemma proof_of_clear_big_entail_wit_1 : clear_big_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Hshape : forall n x lo hi, hi = lo + Z.of_nat n ->
    store_undef_array_rec (fun x lo => EX a, StoreIntAsElement.storeA x lo a) x lo hi n
    |-- EX l, store_array_rec StoreIntAsElement.storeA x lo hi l).
  {
    induction n; intros x lo hi Hhi; simpl.
    - Exists (@nil Z). simpl.
      Intros_p Hlo. split_pure_spatial; [cancel|]. split_pures; dump_pre_spatial; auto; lia.
    - Intros elem.
      sep_apply_l_atomic (IHn x (lo+1) hi ltac:(lia)).
      Intros tail. Exists (elem::tail). simpl. cancel.
  }
  unfold IntArray.full_shape, store_undef_array.
  sep_apply_l_atomic (Hshape 40%nat a 0 40 ltac:(reflexivity)).

  Intros l. Exists l.
  split_pure_spatial; [unfold IntArray.full, store_array, StoreIntAsElement.storeA; cancel|].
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

Lemma proof_of_clear_big_return_wit_1_split_goal_1 : clear_big_return_wit_1_split_goal_1.
Proof. Abort.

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

Lemma proof_of_copy_big_entail_wit_2_split_goal_1 : copy_big_entail_wit_2_split_goal_1.
Proof. Abort.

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

Lemma proof_of_copy_big_return_wit_1_split_goal_1 : copy_big_return_wit_1_split_goal_1.
Proof. Abort.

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

Lemma proof_of_append_product_entail_wit_1_split_goal_1 : append_product_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_append_product_entail_wit_1_split_goal_2 : append_product_entail_wit_1_split_goal_2.
Proof. Abort.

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

Lemma proof_of_append_product_return_wit_1_split_goal_1 : append_product_return_wit_1_split_goal_1.
Proof. Abort.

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

Lemma proof_of_greater_big_entail_wit_2_split_goal_1 : greater_big_entail_wit_2_split_goal_1.
Proof. Abort.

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

Lemma proof_of_greater_big_return_wit_1_split_goal_1 : greater_big_return_wit_1_split_goal_1.
Proof. Abort.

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

Lemma proof_of_greater_big_return_wit_2_split_goal_1 : greater_big_return_wit_2_split_goal_1.
Proof. Abort.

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

Lemma proof_of_greater_big_return_wit_3_split_goal_1 : greater_big_return_wit_3_split_goal_1.
Proof. Abort.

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

Lemma proof_of_P1018_entail_wit_1 : P1018_entail_wit_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hseg : forall (m:nat) lo,
   IntArray.seg_shape dp lo (lo+Z.of_nat m) |--
   EX l, IntArray.seg dp lo (lo+Z.of_nat m) l).
 { induction m as [|m IH]; intros lo.
   - replace (lo+Z.of_nat 0) with lo by lia.
     rewrite IntArray.seg_shape_empty. Exists (@nil Z).
     rewrite IntArray.seg_empty.
     split_pure_spatial; [cancel|dump_pre_spatial;lia].
   - rewrite IntArray.seg_shape_unfold by lia. Intros v.
     replace (lo+Z.of_nat (S m)) with ((lo+1)+Z.of_nat m) by lia.
     sep_apply_l_atomic (IH (lo+1)). Intros l.
     Exists (v::l). rewrite IntArray.seg_unfold. cancel.
 }
 sep_apply_l_atomic (IntArray.full_shape_to_seg_shape dp 13120).
 replace 13120 with (0+Z.of_nat 13120) by reflexivity.
 sep_apply_l_atomic (Hseg 13120%nat 0). Intros l.
 sep_apply_l_atomic (IntArray.seg_to_full dp 0 (0+Z.of_nat 13120) l).
 replace (dp+0*sizeof(INT)) with dp by ring.
 replace (0+Z.of_nat 13120) with 13120 by reflexivity.
 rewrite Z.sub_0_r.
 Exists l. split_pure_spatial.
 - cancel (IntArray.full dp 13120 l). cancel.
 -
 split_pures; dump_pre_spatial; try lia; try assumption.
 unfold sublist. simpl. constructor.
Qed. 

Lemma proof_of_P1018_entail_wit_2_split_goal_1 : P1018_entail_wit_2_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 apply zero_prefix_update__table_initialization; auto.
Qed.

Lemma proof_of_P1018_entail_wit_2 : P1018_entail_wit_2.
Proof.
 aggressive_pre_process.
 Goal_apply proof_of_P1018_entail_wit_2_split_goal_1.
Qed. 

Lemma proof_of_P1018_entail_wit_3_split_goal_1 : P1018_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_P1018_entail_wit_3_split_goal_2 : P1018_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_P1018_entail_wit_3_split_goal_3 : P1018_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_P1018_entail_wit_3_split_goal_4 : P1018_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_P1018_entail_wit_3 : P1018_entail_wit_3.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength dp 13120 (replace_Znth 0 1 table)).
 Intros_p Hlen.
 rewrite Zlength_replace_Znth in Hlen.
 assert (Ht:t=13120) by lia. subst t.
 rewrite <- Hlen, sublist_self in PreH9 by reflexivity.
 pose proof (seed_table_progress__table_initialization input table n Hlen PreH9 ltac:(lia)) as [Hprogress [Hlo Hhi]].
 assert (Hrow : BigValue (sublist 1640 1680 (replace_Znth 0 1 table)) = 0).
 { rewrite unit_block__table_initialization by (auto;lia). reflexivity. }
 Exists (replace_Znth 0 1 table).
 split_pure_spatial.
 - cancel (IntArray.full dp 13120 (replace_Znth 0 1 table)). cancel.
 - split_pures; dump_pre_spatial; auto; lia.
Qed. 

Lemma proof_of_P1018_entail_wit_4_split_goal_1 : P1018_entail_wit_4_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [_ Hzero].
  apply Hzero; lia.
Qed.

Lemma proof_of_P1018_entail_wit_4_split_goal_2 : P1018_entail_wit_4_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct PreH13 as [Hdone Hzero]. unfold ProductTableProgress. split.
  - intros p e Hp He Hen Hpos.
    destruct (Z_lt_ge_dec p pieces) as [Hlt|Hge].
    + apply Hdone; auto.
    + assert (Hpeq : p = pieces) by lia. subst p.
      assert (Heq : BigValue (sublist ((pieces*41+e)*40)
        ((pieces*41+e)*40+40) table) = 0).
      { destruct (Z.eq_dec e 0) as [->|Hne].
        - replace (pieces*41+0) with (pieces*41) by lia. apply PreH14. exact PreH1.
        - apply Hzero; lia. }
      rewrite Heq. apply prefix_empty__table_entries; lia.
  - intros p e Hp He Hpos. apply Hzero; lia.
Qed.

Lemma proof_of_P1018_entail_wit_4 : P1018_entail_wit_4.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1018_entail_wit_4_split_goal_1.
  - Goal_apply proof_of_P1018_entail_wit_4_split_goal_2.
Qed. 

Lemma proof_of_P1018_entail_wit_5_split_goal_1 : P1018_entail_wit_5_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  rewrite (PreH16 PreH1).
  unfold CutMaximum, max_value_of_subset, max_object_of_subset.
  exists 0. split; [split|reflexivity].
  - left. reflexivity.
  - intros b [->|[j [Hj Hv]]]; lia.
Qed.

Lemma proof_of_P1018_entail_wit_5 : P1018_entail_wit_5.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1018_entail_wit_5_split_goal_1.
Qed. 

Lemma proof_of_P1018_entail_wit_6 : P1018_entail_wit_6.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength dp 13120 table).
 Intros_p Hlen.
 Exists table out.
 split_pure_spatial.
 - sep_apply (IntArray.full_split_to_seg dp (((pieces-1)*41+cut)*40+40) 13120 table ltac:(nia)).
   sep_apply (IntArray.seg_split_to_seg dp 0 (((pieces-1)*41+cut)*40) (((pieces-1)*41+cut)*40+40)
     (sublist 0 (((pieces-1)*41+cut)*40+40) table) ltac:(nia)).
   rewrite !Zsublist_Zsublist00 by nia.
   rewrite Zsublist_Zsublist0 by nia.
   rewrite !Z.sub_0_r.
   sep_apply (IntArray.seg_to_full dp (((pieces-1)*41+cut)*40) (((pieces-1)*41+cut)*40+40)
     (sublist (((pieces-1)*41+cut)*40) (((pieces-1)*41+cut)*40+40) table)).
   replace ((((pieces-1)*41+cut)*40+40)-(((pieces-1)*41+cut)*40)) with 40 by lia.
   cancel.
 - split_pures; dump_pre_spatial; try lia; try assumption.
   + eapply Forall_impl with (P:=Z.eq 0); [intros a Ha; unfold Z.eq in Ha; lia|exact PreH1].
   + eapply Forall_impl with (P:=Z.eq 0); [intros a Ha; unfold Z.eq in Ha; lia|exact PreH1].
   + apply forall_sublist__candidate_frames. exact PreH17.
   + apply forall_sublist__candidate_frames. exact PreH18.
   + rewrite zero_value__candidate_frames by exact PreH1.
     rewrite empty_slice__candidate_frames. ring.
Qed. 

Lemma proof_of_P1018_entail_wit_7 : P1018_entail_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  prop_apply_p (IntArray.full_Zlength digits n input).
  Intros_p HinputLength.
  assert (Hd : Forall (fun x : Z => 0 <= x <= 9) input).
  { pose proof PreH20 as Hl. pose proof PreH21 as Hu.
    rewrite Forall_forall in Hl, Hu.
    apply Forall_forall; intros x Hx; specialize (Hl x Hx); specialize (Hu x Hx); lia. }
  assert (Hfactor : PrefixMaximum input (pieces-1) cut
    (BigValue (sublist (((pieces-1)*41+cut)*40)
      (((pieces-1)*41+cut)*40+40) table))).
  { apply (proj1 PreH28); lia. }
  pose proof (candidate_no_truncation__candidate_step input (pieces-1) cut s
    (BigValue (sublist (((pieces-1)*41+cut)*40)
      (((pieces-1)*41+cut)*40+40) table))
    Hd ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hfactor) as Hbound.
  assert (Hnext : BigValue out =
    BigValue (sublist (((pieces-1)*41+cut)*40)
      (((pieces-1)*41+cut)*40+40) table) *
      DecimalSlice input cut (s+1)).
  { rewrite PreH3, PreH30.
    pose proof (decimal_slice_append__candidate_step input cut s ltac:(lia)) as E.
    rewrite E in *.
    replace
      (10 * (BigValue (sublist (((pieces-1)*41+cut)*40)
        (((pieces-1)*41+cut)*40+40) table) * DecimalSlice input cut s) +
       Znth s input 0 * BigValue (sublist (((pieces-1)*41+cut)*40)
        (((pieces-1)*41+cut)*40+40) table))
      with
      (BigValue (sublist (((pieces-1)*41+cut)*40)
        (((pieces-1)*41+cut)*40+40) table) *
       (10 * DecimalSlice input cut s + Znth s input 0)) by ring.
    apply Z.rem_small. exact Hbound. }
  Exists table out.
  split_pure_spatial.
  - cancel (IntArray.full digits n input).
    cancel (IntArray.full candidate 40 out).
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_P1018_entail_wit_8 : P1018_entail_wit_8.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 assert (Hs:s=endpoint) by lia. subst s.
 subst factor.
 set (off:=((pieces-1)*41+cut)*40).
 set (target:=(pieces*41+endpoint)*40).
 assert (Hoff:0<=off /\ off+40<13120) by (unfold off; nia).
 assert (Htarget:0<=target /\ target+40<=13120) by (unfold target; nia).
 prop_apply_p (IntArray.seg_Zlength dp (off+40) 13120 (sublist (off+40) 13120 table)).
 Intros_p Htail.
 assert (Hlen:13120<=Zlength table) by
  (apply (suffix_length__candidate_frames table (off+40)); lia).
 Exists (sublist 0 13120 table) acc.
 split_pure_spatial.
 - sep_apply (IntArray.full_to_seg (dp+off*sizeof(INT)) 40 (sublist off (off+40) table)).
   replace (IntArray.seg (dp+off*sizeof(INT)) 0 40 (sublist off (off+40) table))
     with (IntArray.seg (dp+off*sizeof(INT)) 0 ((off+40)-off) (sublist off (off+40) table)) by (f_equal; lia).
   rewrite <- IntArray.seg_0_shift.
   sep_apply (IntArray.seg_merge_to_seg dp 0 off (off+40)
      (sublist 0 off table) (sublist off (off+40) table) ltac:(lia)).
   rewrite <- (sublist_split 0 (off+40) off table) by lia.
   sep_apply (IntArray.seg_merge_to_full dp 0 (off+40) 13120
      (sublist 0 (off+40) table) (sublist (off+40) 13120 table) ltac:(lia)).
   rewrite <- (sublist_split 0 13120 (off+40) table) by lia.
   rewrite !Z.sub_0_r, !Z.mul_0_l, !Z.add_0_r.
   sep_apply (IntArray.full_split_to_seg dp (target+40) 13120 (sublist 0 13120 table) ltac:(lia)).
   sep_apply (IntArray.seg_split_to_seg dp 0 target (target+40)
      (sublist 0 (target+40) (sublist 0 13120 table)) ltac:(lia)).
   rewrite !Zsublist_Zsublist00 by lia.
   rewrite Zsublist_Zsublist0 by lia. rewrite !Z.sub_0_r.
   sep_apply (IntArray.seg_to_full dp target (target+40) (sublist target (target+40) table)).
   replace (target+40-target) with 40 by lia.
   rewrite !Zsublist_Zsublist0 by lia.
   unfold off, target in *. cancel.
 - split_pures; dump_pre_spatial; try assumption; try reflexivity; try lia.
   + apply forall_sublist__candidate_frames. exact PreH19.
   + apply forall_sublist__candidate_frames. exact PreH20.
   + apply progress_clip__candidate_frames. exact PreH25.
   + rewrite Zsublist_Zsublist0 by (unfold target; nia).
     apply cut_clip__candidate_frames; try lia. exact PreH26.
   + rewrite Zsublist_Zsublist0 by (unfold off; nia). exact PreH27.
Qed. 

Lemma proof_of_P1018_entail_wit_11_1 : P1018_entail_wit_11_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (off := (pieces*41+endpoint)*40) in *.
  prop_apply_p (IntArray.full_Zlength best 40 acc).
  Intros_p Hblock.
  prop_apply_p (IntArray.seg_Zlength dp 0 off (sublist 0 off table)).
  Intros_p Hprefix.
  prop_apply_p (IntArray.seg_Zlength dp (off+40) 13120 (sublist (off+40) 13120 table)).
  Intros_p Hsuffix.
  assert (Hp : 1<=pieces<=7) by lia.
  assert (He : pieces<=endpoint<=40) by lia.
  assert (Hbounds : 0<=off /\ off+40<=13120) by (unfold off;nia).
  assert (Hmax : BigValue acc = Z.max (BigValue (sublist off (off+40) table)) (BigValue acc)).
  { rewrite Z.max_r by lia. reflexivity. }
  pose proof (update_state__cut_update input table acc n pieces endpoint cut (BigValue acc)
    Hp He ltac:(lia) ltac:(fold off;lia) Hblock ltac:(fold off;lia)
    PreH18 PreH19 PreH20 PreH21 PreH22 PreH23 PreH24 Hmax) as [Hlo [Hhi [Hprogress Hcut]]].
  Exists (sublist 0 off table ++ acc ++ sublist (off+40) 13120 table).
  split_pure_spatial.
  - subst best.
    sep_apply (IntArray.full_to_full_shape candidate 40 acc).
    sep_apply (IntArray.full_to_seg (dp+off*sizeof(INT)) 40 acc).
    pose proof (IntArray.seg_0_shift dp off (off+40) acc) as Hshift.
    replace (off+40-off) with 40 in Hshift by lia.
    rewrite <- Hshift.
    sep_apply (IntArray.seg_merge_to_seg dp off (off+40) 13120 acc (sublist(off+40) 13120 table) ltac:(lia)).
    sep_apply (IntArray.seg_merge_to_full dp 0 off 13120 (sublist 0 off table) (acc++sublist(off+40)13120 table) ltac:(lia)).
    rewrite Z.add_0_r.
    replace (13120-0) with 13120 by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_P1018_entail_wit_11_2 : P1018_entail_wit_11_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  set (off := (pieces*41+endpoint)*40) in *.
  prop_apply_p (IntArray.full_Zlength best 40 (sublist off (off+40) table)).
  Intros_p Hblock.
  prop_apply_p (IntArray.seg_Zlength dp 0 off (sublist 0 off table)).
  Intros_p Hprefix.
  prop_apply_p (IntArray.seg_Zlength dp (off+40) 13120 (sublist (off+40) 13120 table)).
  Intros_p Hsuffix.
  assert (Hp : 1<=pieces<=7) by lia.
  assert (He : pieces<=endpoint<=40) by lia.
  assert (Hbounds : 0<=off /\ off+40<=13120) by (unfold off;nia).
  assert (Hmax : BigValue (sublist off (off+40) table) = Z.max (BigValue (sublist off (off+40) table)) (BigValue acc)).
  { rewrite Z.max_l by lia. reflexivity. }
  pose proof (update_state__cut_update input table (sublist off (off+40) table) n pieces endpoint cut (BigValue acc)
    Hp He ltac:(lia) ltac:(fold off;lia) Hblock ltac:(fold off;lia)
    PreH18 PreH19 (forall_sublist__cut_update _ _ _ _ PreH18) (forall_sublist__cut_update _ _ _ _ PreH19) PreH22 PreH23 PreH24 Hmax) as [Hlo [Hhi [Hprogress Hcut]]].
  Exists (sublist 0 off table ++ (sublist off (off+40) table) ++ sublist (off+40) 13120 table).
  split_pure_spatial.
  - subst best.
    sep_apply (IntArray.full_to_full_shape candidate 40 acc).
    sep_apply (IntArray.full_to_seg (dp+off*sizeof(INT)) 40 (sublist off (off+40) table)).
    pose proof (IntArray.seg_0_shift dp off (off+40) (sublist off (off+40) table)) as Hshift.
    replace (off+40-off) with 40 in Hshift by lia.
    rewrite <- Hshift.
    sep_apply (IntArray.seg_merge_to_seg dp off (off+40) 13120 (sublist off (off+40) table) (sublist(off+40) 13120 table) ltac:(lia)).
    sep_apply (IntArray.seg_merge_to_full dp 0 off 13120 (sublist 0 off table) ((sublist off (off+40) table)++sublist(off+40)13120 table) ltac:(lia)).
    rewrite Z.add_0_r.
    replace (13120-0) with 13120 by lia.
    cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed. 

Lemma proof_of_P1018_entail_wit_12_split_goal_1 : P1018_entail_wit_12_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). destruct PreH18 as [_ Hzero]. apply Hzero; lia. Qed.

Lemma proof_of_P1018_entail_wit_12_split_goal_2 : P1018_entail_wit_12_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). assert (cut=endpoint) by lia. subst cut. destruct PreH18 as [Hdone Hzero]. split. - intros p e Hp He Hen Hprogress. destruct (Z.eq_dec p pieces) as [->|Hneq]. + destruct (Z.eq_dec e endpoint) as [->|Hene]. * eapply completed_cut_prefix__table_exits; try eassumption; try lia. split; assumption. * apply Hdone; try assumption; lia. + apply Hdone; try assumption; lia. - intros p e Hp He Hfuture. apply Hzero; try assumption; lia. Qed.

Lemma proof_of_P1018_entail_wit_12 : P1018_entail_wit_12.
Proof. aggressive_pre_process. - Goal_apply proof_of_P1018_entail_wit_12_split_goal_1. - Goal_apply proof_of_P1018_entail_wit_12_split_goal_2. Qed. 

Lemma proof_of_P1018_entail_wit_13_split_goal_1 : P1018_entail_wit_13_split_goal_1.
Proof. LLM_pre_process ltac:(lia || int_auto). destruct PreH15 as [_ Hzero]. specialize (Hzero (pieces+1) 0 ltac:(lia) ltac:(lia) ltac:(lia)). replace ((pieces+1)*41+0) with ((pieces+1)*41) in Hzero by lia. exact Hzero. Qed.

Lemma proof_of_P1018_entail_wit_13_split_goal_2 : P1018_entail_wit_13_split_goal_2.
Proof. LLM_pre_process ltac:(lia || int_auto). destruct PreH15 as [Hdone Hzero]. split; intros p e Hp He; intros; [apply Hdone | apply Hzero]; try assumption; lia. Qed.

Lemma proof_of_P1018_entail_wit_13 : P1018_entail_wit_13.
Proof. aggressive_pre_process. - Goal_apply proof_of_P1018_entail_wit_13_split_goal_1. - Goal_apply proof_of_P1018_entail_wit_13_split_goal_2. Qed. 

Lemma proof_of_P1018_entail_wit_14 : P1018_entail_wit_14.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 prop_apply_p (IntArray.full_Zlength digits n input).
 Intros_p Hinputlen.
 assert (Hd0:Forall (Z.le 0) input) by assumption.
 assert (Hd9:Forall (Z.ge 9) input) by assumption.
 assert (Hd:Forall (fun x=>0<=x<=9) input).
 { rewrite Forall_forall in *. intros x Hin. split; [apply Hd0;exact Hin|pose proof (Hd9 x Hin);lia]. }
 match goal with H:ProductTableProgress _ _ _ _ _ |- _ => destruct H as [Hprogress Hfuture] end.
 pose proof (Hprogress (k+1) n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(left;lia)) as Hprefix.
 pose proof (prefix_maximum_attained__final_result input (k+1) n _ ltac:(lia) ltac:(lia) Hd Hprefix) as Hmax.
 set (off:=((k+1)*41+n)*40) in *.
 Exists table.
 split_pure_spatial.
 - sep_apply_l_atomic (IntArray.full_split_to_seg dp (off+40) 13120 table ltac:(unfold off;lia)).
   sep_apply_l_atomic (IntArray.seg_split_to_seg dp 0 off (off+40) (sublist 0 (off+40) table) ltac:(unfold off;lia)).
   replace (off-0) with off by lia.
   replace (off+40-0) with (off+40) by lia.
   rewrite !Zsublist_Zsublist0 by (unfold off;lia).
   sep_apply_l_atomic (IntArray.seg_to_full dp off (off+40) (sublist off (off+40) table)).
   replace (off+40-off) with 40 by lia.
   cancel.
 - split_pures; dump_pre_spatial; auto.
Qed. 

Lemma proof_of_P1018_return_wit_1_split_goal_1 : P1018_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply forall_sublist__final_result. auto.
Qed.

Lemma proof_of_P1018_return_wit_1_split_goal_2 : P1018_return_wit_1_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  apply forall_sublist__final_result. auto.
Qed.

Lemma proof_of_P1018_return_wit_1_split_goal_spatial : P1018_return_wit_1_split_goal_spatial.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 set (off := ((k+1)*41+n)*40) in *.
 sep_apply_l_atomic (IntArray.full_to_seg (dp+off*sizeof(INT)) 40 (sublist off (off+40) table)).
 rewrite <- (IntArray.seg_shift dp off 0 40 (sublist off (off+40) table)).
 replace (off+0) with off by lia.
 sep_apply_l_atomic (IntArray.seg_merge_to_seg dp 0 off (off+40) (sublist 0 off table) (sublist off (off+40) table) ltac:(unfold off;lia)).
 sep_apply_l_atomic (IntArray.seg_merge_to_full dp 0 (off+40) 13120 (sublist 0 off table ++ sublist off (off+40) table) (sublist (off+40) 13120 table) ltac:(unfold off;lia)).
 replace (dp+0*sizeof(INT)) with dp by lia.
 replace (13120-0) with 13120 by lia.
 sep_apply_l_atomic (IntArray.full_to_full_shape dp 13120 ((sublist 0 off table ++ sublist off (off+40) table) ++ sublist (off+40) 13120 table)).
 cancel.
Qed.

Lemma proof_of_P1018_return_wit_1 : P1018_return_wit_1.
Proof.
 aggressive_pre_process.
 - Goal_apply (proof_of_P1018_return_wit_1_split_goal_spatial input n k dp candidate table).
 - Goal_apply (proof_of_P1018_return_wit_1_split_goal_1 input n k dp candidate table).
 - Goal_apply (proof_of_P1018_return_wit_1_split_goal_2 input n k dp candidate table).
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

Lemma proof_of_P1018_partial_solve_wit_6_pure_split_goal_1 : P1018_partial_solve_wit_6_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: apply forall_sublist__append_arithmetic; assumption.
Qed.

Lemma proof_of_P1018_partial_solve_wit_6_pure_split_goal_2 : P1018_partial_solve_wit_6_pure_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  all: dump_pre_spatial.
  all: apply forall_sublist__append_arithmetic; assumption.
Qed.

Lemma proof_of_P1018_partial_solve_wit_6_pure : P1018_partial_solve_wit_6_pure.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1018_partial_solve_wit_6_pure_split_goal_1.
  - Goal_apply proof_of_P1018_partial_solve_wit_6_pure_split_goal_2.
Qed. 

