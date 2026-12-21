From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_goal.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_proof_auto.
Import naive_C_Rules.
Require Import SimpleC.EE.Applications_human.hashtable.hashtbl_lib.
Local Open Scope sac.
From SimpleC.EE.Applications_human.hashtable Require Import hashtbl_c_program.

Lemma proof_of_hashtbl_remove_return_wit_5 : hashtbl_remove_return_wit_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst k_list.
  assert (Hm1 : m1 k = Some (&(itv # struct "blist" ->ₛ "val"))).
  { unfold node_value_map in PreH11.
    rewrite PreH11.
    unfold map_fun.
    rewrite PreH14.
    reflexivity. }
  assert (Hhash : hash_string k mod NBUCK = ind).
  { assert (Hnonneg : 0 <= hash_string_k k).
    { unfold hash_string_k.
      pose proof (hash_string_in_range k).
      lia. }
    unfold hash_string_k in Hnonneg.
    unfold NBUCK.
    rewrite <- Z.rem_mod_nonneg by lia.
    unfold hash_string_k in PreH23.
    symmetry.
    exact PreH23. }
  assert (Hind : 0 <= ind < 211) by lia.
  assert (Hbucket :
    bucket_map ind =
      Some (buck, (l_prev ++ itv :: l_resres)%list)).
  { rewrite PreH26.
    f_equal.
    rewrite PreH27, PreH8.
    reflexivity. }
  assert (Hcontain :
    contain_all_addrs m1_node (dl_up ++ itv :: dl_downres)).
  { rewrite <- PreH9.
    exact PreH28. }
  assert (Hnodup : NoDup (itv :: l_resres)).
  { rewrite <- PreH8.
    exact PreH13. }
  pose proof (PreH34 PreH3) as [_ Hup].
  sep_apply_l_atomic (ptr_string_name__findref_traversal itv b_key k).
  pose proof (store_name_missing_injective__remove_success_returns m1_node k itv PreH14) as Hmap_injective.
  cbv delta [addr] in Hmap_injective.
  cbv delta [addr].
  prop_apply_p Hmap_injective.
  clear Hmap_injective.
  Intros_p Hinjective.
  sep_apply_l_atomic
    (sllbseg_unlink__remove_success_returns
      (h_bucks + ind * sizeof(PTR)) it l_prev b_next l_resres).
  Intros bucket_head.
  rewrite Hup, PreH1, PreH2.
  sep_apply_l_atomic
    (dllseg_nil_elim__remove_success_returns
      top itv 0 0 PreH3 ltac:(reflexivity)).
  sep_apply_l_atomic
    (dll_zero__remove_success_returns itv dl_downres).
  Intros_p Hdlempty.
  sep_apply_l_atomic
    (frame_dll_nil__remove_success_returns
      (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> 0) 0).
  assert (Hnewlist : nil = (dl_up ++ dl_downres)%list).
  { rewrite Hup, Hdlempty.
    reflexivity. }
  assert (Hnotin : ~ In itv (dl_up ++ dl_downres)).
  { rewrite <- Hnewlist.
    simpl.
    tauto. }
  set (b_new :=
    fun j => if Z.eq_dec j ind
             then Some (bucket_head, (l_prev ++ l_resres)%list)
             else bucket_map j).
  assert (Hnode_new :
    node_value_map
      (KP.remove_map m1_node k)
      (KP.remove_map m1 k)).
  { apply node_value_map_remove__remove_success_returns.
    exact PreH11. }
  assert (Hcontain_new_base :
    contain_all_addrs
      (KP.remove_map m1_node k)
      (dl_up ++ dl_downres)).
  { eapply contain_all_addrs_remove__remove_success_returns; eauto. }
  assert (Hcontain_new :
    contain_all_addrs (KP.remove_map m1_node k) nil).
  { rewrite <- Hnewlist in Hcontain_new_base.
    exact Hcontain_new_base. }
  assert (Hcorrect_new :
    contain_all_correct_addrs (KP.remove_map m1_node k) b_new).
  { unfold b_new.
    eapply contain_all_correct_addrs_remove_bucket__remove_success_returns;
      eauto. }
  assert (Hind_lh : 0 <= ind < Zlength lh).
  { apply (proj1 (PreH29 ind buck)).
    exists ((l_prev ++ itv :: l_resres)%list).
    exact Hbucket. }
  assert (Hrepr_new :
    repr_all_heads (replace_Znth ind bucket_head lh) b_new).
  { unfold b_new.
    eapply repr_all_heads_update_bucket__findref_results; eauto. }
  assert (Hb_new :
    b_new ind = Some (bucket_head, (l_prev ++ l_resres)%list)).
  { unfold b_new.
    destruct (Z.eq_dec ind ind); [reflexivity | contradiction]. }
  assert (Hb_outside :
    forall j, j <> ind -> bucket_map j = b_new j).
  { intros j Hneq.
    unfold b_new.
    destruct (Z.eq_dec j ind); [contradiction | reflexivity]. }
  assert (Hnode_outside :
    forall local_key, local_key <> k ->
      m1_node local_key = KP.remove_map m1_node k local_key).
  { intros local_key Hneq.
    symmetry.
    apply KP.remove_map_diff.
    congruence. }
  pose proof (PtrArray.missing_i_merge_to_full
    h_bucks ind 211 bucket_head lh Hind) as Hmerge_bucket.
  change ((h_bucks + ind * sizeof(PTR)) # Ptr |-> bucket_head **
    PtrArray.missing_i h_bucks ind 0 211 lh |--
    PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh))
    in Hmerge_bucket.
  sep_apply_l_atomic Hmerge_bucket.
  change (sll bucket_head (l_prev ++ l_resres))
    with (store_sll ind (bucket_head, (l_prev ++ l_resres)%list)).
  pose proof (store_map_missing_update__remove_success_returns
      store_sll bucket_map b_new ind
      (bucket_head, (l_prev ++ l_resres)%list) Hb_new Hb_outside) as Hmap_step.
  cbv delta [addr] in Hmap_step.
  cbv delta [addr].
  sep_apply Hmap_step.
  clear Hmap_step.
  pose proof (store_map_missing_to_none__remove_success_returns
      store_name m1_node (KP.remove_map m1_node k) k
      (KP.remove_map_same m1_node k) Hnode_outside) as Hmap_step.
  cbv delta [addr] in Hmap_step.
  cbv delta [addr].
  sep_apply Hmap_step.
  clear Hmap_step.
  assert (Huint_outside :
    forall p, p <> &(itv # struct "blist" ->ₛ "val") ->
      m2 p = PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")) p).
  { intros p Hneq.
    symmetry.
    apply PV.remove_map_diff.
    intro Heq.
    apply Hneq.
    symmetry.
    exact Heq. }
  pose proof (store_map_missing_to_none__remove_success_returns
      store_uint m2 (PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")))
      (&(itv # struct "blist" ->ₛ "val"))
      (PV.remove_map_same m2 (&(itv # struct "blist" ->ₛ "val")))
      Huint_outside) as Hmap_normalized.
  cbv delta [addr] in Hmap_normalized.
  cbv delta [addr].
  sep_apply_l_atomic Hmap_normalized.
  clear Hmap_normalized.
  unfold store_name.
  Intros key_addr.
  Right.
  Exists itv val key_addr 0 0.
  unfold store_hash_skeleton.
  Exists (KP.remove_map m1_node k) nil
    (replace_Znth ind bucket_head lh)
    0 h_bucks b_new.
  split_pure_spatial.
  - unfold NULL, NBUCK.
    cancel (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> 0).
    cancel (dll 0 0 nil).
    cancel (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks).
    fold store_name.
    cancel (dll 0 0 nil).
    cancel (PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh)).
    cancel (store_string key k).
    cancel (removed # Int |-> 1).
    cancel (store_map store_uint (PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")))).
    cancel (&(itv # struct "blist" ->ₛ "key") # Ptr |-> key_addr).
    cancel (store_string key_addr k).
    cancel (&(itv # struct "blist" ->ₛ "up") # Ptr |-> 0).
    cancel (&(itv # struct "blist" ->ₛ "down") # Ptr |-> 0).
    cancel (&(itv # struct "blist" ->ₛ "val") # UInt |-> val).
    change (PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh) **
      (store_map store_name (KP.remove_map m1_node k) ** store_map store_sll b_new) |--
      PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh) **
      (store_map store_sll b_new ** store_map store_name (KP.remove_map m1_node k))).
    cancel (PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh)).
    cancel (store_map store_name (KP.remove_map m1_node k)).
    cancel (store_map store_sll b_new).
  - split_pures.
    + dump_pre_spatial. exact Hm1.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact Hnode_new.
    + dump_pre_spatial. exact Hcontain_new.
    + dump_pre_spatial. exact Hrepr_new.
    + dump_pre_spatial. exact Hcorrect_new.
    + dump_pre_spatial. exact PreH16.
Qed.

Lemma proof_of_hashtbl_remove_return_wit_6 : hashtbl_remove_return_wit_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (Htop : top <> NULL).
  { unfold NULL.
    apply PreH36.
    rewrite PreH1.
    discriminate. }
  rewrite PreH3.
  sep_apply_l_atomic
    (dllseg_end_prev_zero_impossible__remove_success_returns
      z itv top l0_2 Htop).
  Intros_p Hfalse.
  contradiction.
Qed.

Lemma proof_of_hashtbl_remove_return_wit_7 : hashtbl_remove_return_wit_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst k_list.
  assert (Hm1 : m1 k = Some (&(itv # struct "blist" ->ₛ "val"))).
  { unfold node_value_map in PreH13.
    rewrite PreH13.
    unfold map_fun.
    rewrite PreH16.
    reflexivity. }
  assert (Hhash : hash_string k mod NBUCK = ind).
  { assert (Hnonneg : 0 <= hash_string_k k).
    { unfold hash_string_k.
      pose proof (hash_string_in_range k).
      lia. }
    unfold hash_string_k in Hnonneg.
    unfold NBUCK.
    rewrite <- Z.rem_mod_nonneg by lia.
    unfold hash_string_k in PreH25.
    symmetry.
    exact PreH25. }
  assert (Hind : 0 <= ind < NBUCK).
  { unfold NBUCK; lia. }
  assert (Hbucket :
    bucket_map ind = Some (buck, l_prev ++ itv :: l_resres)).
  { rewrite PreH28.
    f_equal.
    rewrite PreH29, PreH10.
    reflexivity. }
  assert (Hcontain :
    contain_all_addrs m1_node (dl_up ++ itv :: dl_downres)).
  { rewrite <- PreH11.
    exact PreH30. }
  assert (Hnodup : NoDup (itv :: l_resres)).
  { rewrite <- PreH10.
    exact PreH15. }
  sep_apply_l_atomic
    (ptr_string_name__findref_traversal itv b_key k).
  pose proof (store_name_missing_injective__remove_success_returns m1_node k itv PreH16) as Hmap_injective.
  cbv delta [addr] in Hmap_injective.
  cbv delta [addr].
  prop_apply_p Hmap_injective.
  clear Hmap_injective.
  Intros_p Hinjective.
  pose proof (rebuild_removed_node_spatial__remove_success_returns
      h_bucks ind lh bucket_map it l_prev b_next l_resres Hind) as Hrebuild.
  cbv delta [addr] in Hrebuild.
  cbv delta [addr].
  sep_apply_l_atomic Hrebuild.
  clear Hrebuild.
  Intros bucket_head.
  set (b_new :=
    fun j => if Z.eq_dec j ind
             then Some (bucket_head, l_prev ++ l_resres)
             else bucket_map j).
  fold b_new.
  rewrite PreH1.
  sep_apply_l_atomic
    (dll_zero_nil__remove_success_returns itv dl_downres).
  Intros_p Hdlempty.
  set (P :=
    store_string key k **
    (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks **
     (&(itv # struct "blist" ->ₛ "val") # UInt |-> val **
      (store_map_missing_i store_uint m2
         (&(itv # struct "blist" ->ₛ "val")) **
       (&(itv # struct "blist" ->ₛ "down") # Ptr |-> 0 **
        (&(itv # struct "blist" ->ₛ "up") # Ptr |-> dl_prev **
         (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top **
          removed # Int |-> 1)))))) : Assertion).
  fold b_new.
  fold P.
  etransitivity.
  - apply
      (dllseg_singleton_four_frames__remove_success_returns
      (PtrArray.full h_bucks 211
        (replace_Znth ind bucket_head lh))
      (store_map store_sll
        (fun j => if Z.eq_dec j ind
                  then Some (bucket_head, l_prev ++ l_resres)
                  else bucket_map j))
      (@store_map_missing_i (list Z) Z store_name m1_node k)
      (store_name k itv)
      P top dl_prev 0 dl_prev_prev dl_up_prefix PreH4).
  - unfold P.
  assert (Hnewlist :
    dl_up_prefix ++ dl_prev :: nil = dl_up ++ dl_downres).
  { rewrite Hdlempty, PreH3, PreH2.
    rewrite app_nil_r.
    reflexivity. }
  set (P2 :=
    &(itv # struct "blist" ->ₛ "up") # Ptr |-> dl_prev **
    (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top **
     removed # Int |-> 1) : Assertion).
  fold P2.
  etransitivity.
  { apply
      (expose_removed_down_with_dll__remove_success_returns
        (PtrArray.full h_bucks 211
          (replace_Znth ind bucket_head lh))
        (store_map store_sll
          (fun j => if Z.eq_dec j ind
                    then Some (bucket_head, l_prev ++ l_resres)
                    else bucket_map j))
        (@store_map_missing_i (list Z) Z store_name m1_node k)
        (store_name k itv)
        (store_string key k)
        (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks)
        (&(itv # struct "blist" ->ₛ "val") # UInt |-> val)
        (store_map_missing_i store_uint m2
          (&(itv # struct "blist" ->ₛ "val")))
        P2 (dl_up_prefix ++ dl_prev :: nil) itv 0 top 0). }
  Intros_p Hnotin_actual.
  assert (Hnotin : ~ In itv (dl_up ++ dl_downres)).
  { rewrite <- Hnewlist.
    exact Hnotin_actual. }
  pose proof
    (remove_node_model_invariants__remove_success_returns
      m1_node m1 bucket_map k itv dl_up dl_downres lh ind buck
      l_prev l_resres bucket_head Hinjective PreH13 Hcontain PreH31
      PreH32 PreH16 (eq_sym Hhash) Hbucket PreH14 Hnodup Hnotin)
    as Hmodels.
  destruct Hmodels as [Hnode_new [Hcontain_new [Hrepr_new Hcorrect_new]]].
  fold b_new in Hrepr_new, Hcorrect_new.
  assert (Hcontain_actual :
    contain_all_addrs
      (KP.remove_map m1_node k) (dl_up_prefix ++ dl_prev :: nil)).
  { rewrite Hnewlist.
    exact Hcontain_new. }
  assert (Hnode_outside : forall local_key, local_key <> k ->
    m1_node local_key = KP.remove_map m1_node k local_key).
  { intros local_key Hneq.
    symmetry.
    apply KP.remove_map_diff.
    congruence. }
  pose proof (store_map_missing_to_none__remove_success_returns
      store_name m1_node (KP.remove_map m1_node k) k
      (KP.remove_map_same m1_node k) Hnode_outside) as Hmap_normalized.
  cbv delta [addr] in Hmap_normalized.
  cbv delta [addr].
  sep_apply_l_atomic Hmap_normalized.
  clear Hmap_normalized.
  assert (Huint_outside :
    forall p, p <> &(itv # struct "blist" ->ₛ "val") ->
      m2 p = PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")) p).
  { intros p Hneq.
    symmetry.
    apply PV.remove_map_diff.
    congruence. }
  pose proof (store_map_missing_to_none__remove_success_returns
      store_uint m2 (PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")))
      (&(itv # struct "blist" ->ₛ "val"))
      (PV.remove_map_same m2 (&(itv # struct "blist" ->ₛ "val")))
      Huint_outside) as Hmap_normalized.
  cbv delta [addr] in Hmap_normalized.
  cbv delta [addr].
  sep_apply_l_atomic Hmap_normalized.
  clear Hmap_normalized.
  unfold store_name.
  Intros key_addr.
  Right.
  Exists itv val key_addr dl_prev 0.
  unfold store_hash_skeleton.
  Exists (KP.remove_map m1_node k)
    (dl_up_prefix ++ dl_prev :: nil)
    (replace_Znth ind bucket_head lh)
    top h_bucks b_new.
  split_pure_spatial.
  + unfold NULL, NBUCK, P2, b_new, store_name.
    change addr with Z.
    cancel (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top).
    cancel (dll top 0 (dl_up_prefix ++ dl_prev :: nil)).
    cancel (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks).
    cancel (PtrArray.full h_bucks 211 (replace_Znth ind bucket_head lh)).
    cancel (@store_map Z (Z * list Z) store_sll b_new).
    cancel (@store_map (list Z) Z store_name (KP.remove_map m1_node k)).
    cancel (store_string key k).
    cancel (removed # Int |-> 1).
    cancel (store_map store_uint (PV.remove_map m2 (&(itv # struct "blist" ->ₛ "val")))).
    cancel (&(itv # struct "blist" ->ₛ "key") # Ptr |-> key_addr).
    cancel (store_string key_addr k).
    cancel (&(itv # struct "blist" ->ₛ "up") # Ptr |-> dl_prev).
    cancel (&(itv # struct "blist" ->ₛ "val") # UInt |-> val).
    cancel (&(itv # struct "blist" ->ₛ "down") # Ptr |-> 0).
  + split_pures.
    * dump_pre_spatial. exact Hm1.
    * dump_pre_spatial. exact PreH17.
    * dump_pre_spatial. reflexivity.
    * dump_pre_spatial. exact Hnode_new.
    * dump_pre_spatial. exact Hcontain_actual.
    * dump_pre_spatial. exact Hrepr_new.
    * dump_pre_spatial. exact Hcorrect_new.
    * dump_pre_spatial. exact PreH18.
Qed.

Lemma proof_of_hashtbl_remove_partial_solve_wit_3_pure_split_goal_1 : hashtbl_remove_partial_solve_wit_3_pure_split_goal_1.
Proof.
Abort.

Lemma proof_of_hashtbl_remove_partial_solve_wit_3_pure : hashtbl_remove_partial_solve_wit_3_pure.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply derivable1s_coq_prop_r.
  unfold current_bucket_suffix.
  split.
  - exact PreH13.
  - exists buck.
    rewrite PreH10 in PreH9.
    exact PreH9.
Qed.

Lemma proof_of_hashtbl_remove_partial_solve_wit_5_pure_split_goal_1 : hashtbl_remove_partial_solve_wit_5_pure_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  apply PreH35.
  rewrite PreH1.
  discriminate.
Qed.

Lemma proof_of_hashtbl_remove_partial_solve_wit_5_pure : hashtbl_remove_partial_solve_wit_5_pure.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_hashtbl_remove_partial_solve_wit_5_pure_split_goal_1.
Qed.

Lemma proof_of_hashtbl_remove_which_implies_wit_1 : hashtbl_remove_which_implies_wit_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold store_hash_skeleton.
  Intros m1_node l lh top h_bucks b.
  Exists m1_node l lh h_bucks top b.
  unfold NULL, NBUCK.
  split_pure_spatial.
  - normalize.
    change addr with Z.
    cancel (&(h # struct "hashtbl" ->ₛ "top") # Ptr |-> top).
    cancel (dll top 0 l).
    cancel (&(h # struct "hashtbl" ->ₛ "bucks") # Ptr |-> h_bucks).
    cancel (PtrArray.full h_bucks 211 lh).
    cancel (@store_map Z (Z * list Z) store_sll b).
    cancel (@store_map (list Z) Z store_name m1_node).
  - split_pures.
    all: dump_pre_spatial.
    all: assumption.
Qed.

Lemma proof_of_hashtbl_remove_which_implies_wit_2 : hashtbl_remove_which_implies_wit_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  unfold current_bucket_suffix in PreH7.
  destruct PreH7 as [Hcontain [buck Hbucket]].
  destruct l_res as [|r l_resres].
  - simpl sll.
    Intros_p Hzero.
    contradiction.
  - simpl sll.
    Intros b_next.
    subst r.
    destruct dl_down as [|d dl_downres].
    + simpl dll.
      Intros_p Hzero.
      contradiction.
    + simpl dll.
      Intros b_down.
      subst d.
      destruct
        (current_bucket_nonnull_has_key__findref_traversal
          m1_node bucket_map ind buck l_prev b l_resres Hcontain Hbucket)
        as [k_list Hname].
      assert (Hvalue_addr :
        m1 k_list = Some &(b # struct "blist" ->ₛ "val")).
      { unfold node_value_map in PreH4.
        rewrite PreH4.
        unfold map_fun.
        rewrite Hname.
        reflexivity. }
      destruct (proj1 PreH3 k_list) as
        [Hnone | [value_addr [val [Hvalue_addr' Hvalue]]]].
      * rewrite Hvalue_addr in Hnone.
        discriminate.
      * rewrite Hvalue_addr in Hvalue_addr'.
        inversion Hvalue_addr'.
        subst value_addr.
        pose proof (store_map_split store_name k_list b m1_node Hname) as Hmap_normalized.
        cbv delta [addr] in Hmap_normalized.
        cbv delta [addr].
        sep_apply_l_atomic Hmap_normalized.
        clear Hmap_normalized.
        unfold store_name.
        Intros b_key.
        pose proof (store_map_split store_uint &(b # struct "blist" ->ₛ "val") val m2 Hvalue) as Hmap_normalized.
        cbv delta [addr] in Hmap_normalized.
        cbv delta [addr].
        sep_apply_l_atomic Hmap_normalized.
        clear Hmap_normalized.
        Exists k_list l_resres dl_downres val b_key b_next b_down.
        split_pure_spatial.
        -- normalize; repeat cancel.
        -- split_pures.
           all: dump_pre_spatial.
           all: auto.
Qed.

Lemma proof_of_hashtbl_remove_which_implies_wit_3 : hashtbl_remove_which_implies_wit_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst dl_up.
  sep_apply_l_atomic
    (dllseg_split_last__remove_setup_extraction
      top top_next b 0 dl_prev dl_up_tail ltac:(assumption)).
  Intros dl_prev_prev dl_up_prefix.
  Exists dl_up_prefix dl_prev_prev.
  split_pure_spatial.
  - normalize; repeat cancel.
  - dump_pre_spatial.
    assumption.
Qed.

Lemma proof_of_hashtbl_remove_which_implies_wit_4 : hashtbl_remove_which_implies_wit_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  destruct dl_downres as [|head tail].
  - simpl dll.
    Intros_p Hnull.
    unfold derivable1.
    intros.
    exfalso.
    unfold NULL in Hnull.
    congruence.
  - simpl dll.
    Intros b_down_down.
    Exists b_down_down tail.
    subst head.
    split_pure_spatial.
    + normalize; repeat cancel.
    + dump_pre_spatial.
      reflexivity.
Qed.
