Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import String.
Require Import Permutation.

From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From compcert.lib Require Export Integers.

From SimpleC.SL Require Import Mem.
From SimpleC.SL Require Export IntLib.
From AUXLib Require Export ListLib.
From SimpleC.SL Require Export CommonAssertion.

Require Import SimpleC.Common.CTypes.
From SimpleC.CoreLang Require Import CTypes.
From MonadLib.MonadErr Require Import MonadErrBasic MonadErrHoare.
Import ListNotations.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.

Class STS : Type := {
  token : Type;
  STS_state : Type;
  TokenSet := token -> Prop;
  STS_state_transition : Type := (STS_state * TokenSet) -> (STS_state * TokenSet) -> Prop;
  Transition : STS_state_transition;
  InvownedToken : STS_state -> TokenSet
}.

Section lowlevel_state.

Context {S : STS}.

Record Lstate : Type := mk_Lstate {
  s_mem : mem ;
  s_STS : STS_state -> Prop; 
  s_token : TokenSet;
}.

Theorem Lstate_eq_split : forall n m, n.(s_mem) = m.(s_mem) -> n.(s_STS) == m.(s_STS) -> n.(s_token) == m.(s_token) ->
n = m.
Proof.
  intros.
  destruct n,m; simpl in *.
  assert (s_STS0 = s_STS1). { apply pred_ext1; tauto. }
  assert (s_token0 = s_token1). { apply pred_ext1; tauto. }
  subst. auto.
Qed.

Definition TokenSet_join (s1 s2 s3 : TokenSet) : Prop :=
  s3 == s1 ∪ s2 /\ s1 ∩ s2 == ∅.

Definition valid_transtion (s1 s2: STS_state * TokenSet) : Prop := 
  match s1, s2 with 
  | (st1, token1), (st2, token2) =>  
      exists tkf,
        TokenSet_join (InvownedToken st1) token1 tkf /\ 
        TokenSet_join (InvownedToken st2) token2 tkf
  end.

Definition valid_Lstate (ls : Lstate) := forall s, s_STS ls s -> s_token ls ∩ InvownedToken s == ∅.

Definition transtion_disjoint_preserved (T : STS_state_transition) := forall s1 s2 token1 token2,
  T (s1,token1) (s2,token2) ->
  token1 ∩ InvownedToken s1 == ∅ /\ token2 ∩ InvownedToken s2 == ∅.

Definition transition_token_preserved (T : STS_state_transition) := forall s1 s2 token1 token2 tf, 
  T (s1,token1) (s2,token2) ->
  TokenSet_join token1 (InvownedToken s1) tf <-> TokenSet_join token2 (InvownedToken s2) tf.  

Definition STS_state_join (s1 s2 s3 : STS_state -> Prop) : Prop :=
  s3 == s1 ∩ s2.

Definition state_join (s1 s2 s3 : Lstate) : Prop := 
  mem_join s1.(s_mem) s2.(s_mem) s3.(s_mem) /\ 
  TokenSet_join s1.(s_token) s2.(s_token) s3.(s_token) /\ 
  STS_state_join s1.(s_STS) s2.(s_STS) s3.(s_STS).

Theorem valid_state_join : forall s1 s2 s3, 
  state_join s1 s2 s3 ->
  valid_Lstate s1 -> valid_Lstate s2 ->
  valid_Lstate s3.
Proof.
  intros. destruct H as [? [? ?]].
  unfold valid_Lstate in *.
  intros.
  unfold STS_state_join, TokenSet_join in *.
  destruct H2.
  rewrite H2.
  rewrite Sets_intersect_union_distr_r.
  sets_unfold in H3.
  apply H3 in H4.
  destruct H4.
  specialize (H0 _ H4).
  specialize (H1 _ H6).
  rewrite H0. rewrite H1. rewrite Sets_empty_union. reflexivity.
Qed. 

(* rely_closed may be used when proof*)
Definition rely_closed (ls : Lstate) (T : STS_state_transition) : Prop := forall s1 s2,
  ls.(s_STS) s1 -> 
  T (s1 , Sets.complement (ls.(s_token) ∪ InvownedToken s1)) (s2, Sets.complement (ls.(s_token) ∪ InvownedToken s2)) -> 
  ls.(s_STS) s2 .

Definition Closed_transition (T : STS_state_transition) := forall s1 s2 token1 token2 token3,
  T (s1, token1) (s2, token2) ->
    token1 ∩ token3 == ∅ ->
    token3 ∩ InvownedToken s1 == ∅ ->
  T (s1, token1 ∪ token3) (s2, token2 ∪ token3).

Theorem keep_rely_closed : forall ls1 ls2 ls3,
  state_join ls1 ls2 ls3 -> 
  valid_Lstate ls1 ->
  valid_Lstate ls2 ->
  rely_closed ls1 Transition ->
  rely_closed ls2 Transition ->
  transtion_disjoint_preserved Transition ->
  transition_token_preserved Transition ->
  Closed_transition Transition ->
  rely_closed ls3 Transition.
Proof.
  intros.
  rename H0 into valid_ls1.
  rename H1 into valid_ls2.
  rename H4 into valid_trans_disjoin.
  rename H5 into valid_trans_token.
  rename H6 into Closed_transition.
  unfold state_join in *.
  unfold rely_closed. intros.
  destruct H as [? [ ? ? ]].
  unfold TokenSet_join in H4.
  unfold STS_state_join in H5.
  sets_unfold in H5.
  intros.
  apply H5. apply H5 in H0. 
  clear H5.
  replace (s_token ls3) with (s_token ls1 ∪ s_token ls2) in H1.
  2: { 
    apply pred_ext1.
    intros.
    destruct H4. sets_unfold in H4.
    rewrite H4. sets_unfold. tauto.
  }
  destruct H4, H0. sets_unfold in H5.
  assert (Sets.complement (s_token ls1 ∪ s_token ls2) == Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1) ∪ InvownedToken s1).
  {
    rewrite! Sets_complement_union.
    rewrite! Sets_union_intersect_distr_r.
    rewrite Sets_complement_self_union.
    rewrite Sets_intersect_full.
    rewrite <- Sets_union_intersect_distr_r.
    sets_unfold.
    intros.
    split ; intros ; try tauto.
    destruct H7 ; try tauto.
    split ; intro.
    + specialize (valid_ls1 _ H0).
      sets_unfold in valid_ls1.
      eapply valid_ls1 ; eauto. 
    + specialize (valid_ls2 _ H6).
      sets_unfold in valid_ls2.
      eapply valid_ls2 ; eauto.
  }
  assert (Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1) ∩ InvownedToken s1 == ∅).
  {
    rewrite !Sets_complement_union.
    rewrite Sets_intersect_assoc.
    rewrite Sets_complement_self_intersect.
    rewrite Sets_intersect_empty. reflexivity.
  }
  split.
  - eapply (H2 s1) ; eauto ; try tauto.
  hnf in valid_trans_token.
    specialize (valid_trans_token _ _ _ _ (Sets.complement
    (s_token ls1 ∪ s_token ls2)) H1).
    unfold TokenSet_join in valid_trans_token.
    assert (Sets.complement (s_token ls1 ∪ InvownedToken s1) == Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1) ∪ (s_token ls2)).
    {
      rewrite! Sets_complement_union.
      rewrite! Sets_union_intersect_distr_r.
      rewrite Sets_complement_self_union.
      rewrite Sets_intersect_full.
      rewrite <- Sets_union_intersect_distr_r.
      sets_unfold.
      intros.
      split ; intros ; try tauto.
      destruct H9 ; split ; intro ; try tauto.
      + eapply H5 ; eauto.
      + specialize (valid_ls2 _ H6).
        sets_unfold in valid_ls2.
        eapply valid_ls2 ; eauto.
    }
    assert (Sets.complement (s_token ls1 ∪ s_token ls2) ==
    Sets.complement
      (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2)
    ∪ InvownedToken s2 /\
    Sets.complement
      (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2)
    ∩ InvownedToken s2 == ∅). { apply valid_trans_token. tauto. } 
    clear valid_trans_token.
    replace (Sets.complement (s_token ls1 ∪ InvownedToken s1)) with 
      ((Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1)) ∪ (s_token ls2)). 
    2: {
      sets_unfold.
      apply pred_ext1. sets_unfold in H9. intro. rewrite H9. reflexivity.
    }
    destruct H10.
    replace (Sets.complement (s_token ls1 ∪ InvownedToken s2)) with 
      (Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2) ∪ (s_token ls2)).
    2:{
      sets_unfold.
      apply pred_ext1. intros.
      sets_unfold in H5.
      split.
      - intros. intro. destruct H12 ; try tauto.
        destruct H13.
        + eapply H5 ; eauto.
        + assert (~ (s_token ls1 a \/ s_token ls2 a)).
          { sets_unfold in H10.
            apply H10. tauto.
          }
          tauto.
      - intros. tauto.
      }
    eapply Closed_transition ; eauto.
    sets_unfold. intros ; split ; intros ; tauto.
  - eapply (H3 s1) ; eauto ; try tauto.
  specialize (valid_trans_token _ _ _ _ (Sets.complement
  (s_token ls1 ∪ s_token ls2)) H1).
  unfold TokenSet_join in valid_trans_token.
  assert (Sets.complement (s_token ls2 ∪ InvownedToken s1) == Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1) ∪ (s_token ls1)).
  {
    rewrite! Sets_complement_union.
    rewrite! Sets_union_intersect_distr_r.
    rewrite Sets_complement_self_union.
    rewrite Sets_full_intersect.
    rewrite <- Sets_union_intersect_distr_r.
    sets_unfold.
    intros.
    split ; intros ; try tauto.
    destruct H9 ; split ; intro ; try tauto.
    + eapply H5 ; eauto.
    + specialize (valid_ls1 _ H0).
      sets_unfold in valid_ls1.
      eapply valid_ls1 ; eauto.
  }
  assert (Sets.complement (s_token ls1 ∪ s_token ls2) == Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2) ∪ InvownedToken s2 /\ Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2) ∩ InvownedToken s2 == ∅). { apply valid_trans_token ; tauto. } 
  clear valid_trans_token.
  replace (Sets.complement (s_token ls2 ∪ InvownedToken s1)) with 
    ((Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s1)) ∪ (s_token ls1)). 
  2: {
    sets_unfold.
    apply pred_ext1. sets_unfold in H9. intro. rewrite H9. reflexivity.
  }
  destruct H10.
  replace (Sets.complement (s_token ls2 ∪ InvownedToken s2)) with 
    (Sets.complement (s_token ls1 ∪ s_token ls2 ∪ InvownedToken s2) ∪ (s_token ls1)).
  2:{
    sets_unfold.
    apply pred_ext1. intros.
    sets_unfold in H7.
    split.
    - intros. intro. destruct H12 ; try tauto.
      destruct H13.
      + eapply H5 ; eauto.
      + assert (~ (s_token ls1 a \/ s_token ls2 a)).
        { sets_unfold in H10.
          apply H10. tauto.
        }
        tauto.
    - intros. tauto.
    }
  eapply Closed_transition ; eauto.
  sets_unfold. intros ; split ; intros ; tauto.
Qed. 

Definition state_empty (s: Lstate) : Prop := 
  mem_empty s.(s_mem) /\ 
  s.(s_token) == ∅ /\ s.(s_STS) == Sets.full.

Definition empty_state : Lstate :=  {|
  s_mem := empty_mem ;
  s_STS := Sets.full;
  s_token := ∅
|}.

Lemma empty_state_is_empty : state_empty empty_state.
Proof.
  unfold empty_state.
  repeat split ; simpl ; auto. 
Qed.

End lowlevel_state.

Module Type STS_def.
  Parameter sts : STS.
End STS_def.

Module Type ResourceCSL (L_STS: STS_def) <: SeparationLogicSig.

Import L_STS.

(* Modle Names: LanguageSig. *)

  Definition model : Type := @Lstate sts.

  Definition expr := model -> Prop .

  Definition join : model -> model -> model -> Prop := state_join.
  
  Definition is_unit : model -> Prop := state_empty.

(* End LanguageSig. *)

Include DerivedNamesSig.

(* Rules <: PrimitiveRuleSig Names *)

  Theorem unit_join : (forall n : model, exists u : model, is_unit u /\ join n u n) .
  Proof.
    intros. exists empty_state.
    unfold is_unit , join , state_join.
    split ; [apply empty_state_is_empty | ].
    intros. 
    split ;  [solve_empmem | unfold empty_state ; simpl; split].
    - unfold TokenSet_join. sets_unfold. tauto.
    - unfold STS_state_join. sets_unfold.  tauto. 
  Qed.
      
  Theorem unit_spec : (forall n m u : model, is_unit u -> join n u m -> n = m) .
  Proof.
    intros.
    unfold is_unit, join in *.
    destruct H0 as [? [? ?]].
    destruct H as [? [? ?]].
    apply mem_empty_IS_empty_mem' in H. 
    rewrite H in *.
    apply mem_join_emp_r in H0.
    unfold TokenSet_join in *.
    unfold STS_state_join in *.
    rewrite H3 in H1. rewrite H4 in H2.
    destruct H1.
    rewrite Sets_union_empty in H1.
    rewrite Sets_intersect_full in H2.
    apply Lstate_eq_split; auto ; try (symmetry ; tauto).
  Qed.

  Theorem join_comm : (forall m1 m2 m : model, join m1 m2 m -> join m2 m1 m).
  Proof.
    intros.
    unfold join , state_join, TokenSet_join in *.
    destruct H as [? [? ?]].
    split ; [|split].
    - apply mem_join_comm ; auto.
    - destruct H0. rewrite H0. rewrite Sets_union_comm.
      split ; [reflexivity | rewrite Sets_intersect_comm ; auto]. 
    - unfold STS_state_join in *.
      rewrite H1. rewrite Sets_intersect_comm. reflexivity.
  Qed.  

  Theorem join_assoc : (forall mx my mz mxy mxyz : model, join mx my mxy -> join mxy mz mxyz -> exists myz : model, join my mz myz /\ join mx myz mxyz).
  Proof.
    intros.
    unfold join , state_join, TokenSet_join, STS_state_join in *.
    destruct H as [? [[? ?] ?]].
    destruct H0 as [? [[? ?] ?]].
    exists (mk_Lstate (merge (s_mem my) (s_mem mz)) (s_STS my ∩ s_STS mz) (s_token my ∪ s_token mz)).
    simpl. 
    split ; (split ; [ | split ]).
    - apply disjoint_merge_mem_join.
      pose proof (mem_join_disjoint H0).
      apply disjoint_comm.
      eapply disjoint_mem_join_r ; eauto.
      apply disjoint_comm ; auto.
    - split ; try reflexivity.
      revert H1 H2 H4 H5.
      sets_unfold ; intros.
      split ; try tauto.
      intros. destruct H7.
      erewrite <- H5.
      split ; eauto.
      apply H1 ; auto.
    - reflexivity.
    - apply mem_join_merge_assoc_l.
      + eapply mem_join_disjoint ; eauto.
      + apply mem_join_eqmerge in H.
        rewrite <- H. auto.
    - split.
      + rewrite H4. rewrite H1.
        rewrite Sets_union_assoc. reflexivity.
      + rewrite Sets_intersect_union_distr_l.
        rewrite H2. rewrite Sets_empty_union.
        revert H1 H2 H4 H5.
        sets_unfold ; intros.
        split ; try tauto.
        intros. destruct H7.
        erewrite <- H5.
        split ; eauto.
        apply H1 ; auto.
    - rewrite H6. rewrite H3.
      rewrite Sets_intersect_assoc. reflexivity.
  Qed.  

(* End Rules. *)

Include LogicTheoremSig'.

Arguments exp {A}.


(* The following are basic definitions *)

Definition mstore (p: addr) (v: Z) : expr := 
  fun Lst => exists v',
             Byte.eqm v v' /\
             Lst.(s_mem) = single_byte_mem p v' /\ 
             Lst.(s_STS) == Sets.full /\ 
             Lst.(s_token) == ∅.

Definition mstore_noninit (p: addr) : expr :=
  fun Lst => Lst.(s_STS) == Sets.full /\ 
             Lst.(s_token) == ∅ /\
             ((Lst.(s_mem) = single_Noninit_mem p) \/ 
                (exists v, Lst.(s_mem) = single_byte_mem p v) ).

Theorem mstore_mstore_noninit:
  forall p v s,
    mstore p v s ->
    mstore_noninit p s.
Proof.
  unfold mstore, mstore_noninit.
  intros.
  destruct H as [v' ?].
  split; [tauto | ].
  split; [tauto | ].
  right.
  exists v'.
  tauto.
Qed.

Theorem mstore_eqm: forall p v v',
  Byte.eqm v v' ->
  derivable1 (mstore p v) (mstore p v').
Proof.
  intros.
  unfold mstore, derivable1.
  intros m [v'' [? ?] ].
  exists v''.
  split; [| tauto].
  eapply Byte.eqm_trans.
  + apply Byte.eqm_sym, H.
  + apply H0.
Qed.

Theorem dup_mstore_noninit: 
  forall x,
    derivable1
      (sepcon (mstore_noninit x) (mstore_noninit x))
      (coq_prop False).
Proof.
  unfold mstore_noninit, sepcon, derivable1.
  intros.
  destruct H as [m1 [m2 [? [[? [? Hm1]] [? [? Hm2]]]]]].
  unfold join, state_join in H.
  destruct H as [Hjoin ?].
  unfold mem_join in Hjoin.
  specialize (Hjoin x).
  destruct Hjoin as [ | [ | [ | [ | ]]]].
  + destruct H4 as [? [? ?]].
    destruct Hm1.
    - rewrite H7 in H4.
      unfold single_Noninit_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
    - destruct H7 as [v H7].
      rewrite H7 in H4.
      unfold single_byte_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
  + destruct H4 as [? [? ?]].
    destruct Hm1.
    - rewrite H7 in H4.
      unfold single_Noninit_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
    - destruct H7 as [v H7].
      rewrite H7 in H4.
      unfold single_byte_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
  + destruct H4 as [? [? ?]].
    destruct Hm2.
    - rewrite H7 in H5.
      unfold single_Noninit_mem in H5.
      rewrite Z.eqb_refl in H5.
      discriminate.
    - destruct H7 as [v H7].
      rewrite H7 in H5.
      unfold single_byte_mem in H5.
      rewrite Z.eqb_refl in H5.
      discriminate.
  + destruct H4 as [v' [? [? ?]]].
    destruct Hm1.
    - rewrite H7 in H4.
      unfold single_Noninit_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
    - destruct H7 as [v H7].
      rewrite H7 in H4.
      unfold single_byte_mem in H4.
      rewrite Z.eqb_refl in H4.
      discriminate.
  + destruct H4 as [v' [? [? ?]]].
    destruct Hm2.
    - rewrite H7 in H5.
      unfold single_Noninit_mem in H5.
      rewrite Z.eqb_refl in H5.
      discriminate.
    - destruct H7 as [v H7].
      rewrite H7 in H5.
      unfold single_byte_mem in H5.
      rewrite Z.eqb_refl in H5.
      discriminate.
Qed.

Definition at_states (P: STS_state -> Prop): expr :=
  fun Q => 
    Q.(s_mem) = empty_mem /\
    Sets.equiv P Q.(s_STS) /\
    Sets.equiv Q.(s_token) Sets.empty.

Definition has_tokens (P: TokenSet): expr :=
  fun Q => 
    Q.(s_mem) = empty_mem /\
    Sets.equiv Q.(s_STS) Sets.empty /\
    Sets.equiv P Q.(s_token).

Include IterSepconLibSig.

End ResourceCSL.

(* The resource algebra stays independent of the shared function environment.
   Functions run over the entire memory/STS/token resource, not just memory. *)
Module Type CSL (L_STS : STS_def) <: SeparationLogicSig.
Import L_STS.
Module Resource.
  Include ResourceCSL L_STS.
End Resource.
Definition resource : Type := @Lstate sts.

(* Modle Names: LanguageSig. *)
  Definition ParamSig : Type := list SimpleCtype.
  Definition FuncSig : Type := ParamSig * SimpleCtype.
  Export SimpleC.Common.CTypes.
  Export SimpleC.CoreLang.CTypes.

  Definition RetType (t : SimpleCtype) : Type :=
    match t with
    | CT_basic CT_void => unit
    | _ => Z
    end.

  Fixpoint ParamTuple (ts : ParamSig) : Type :=
    match ts with
    | nil => unit
    | t :: nil => Z
    | t :: ts' => (Z * ParamTuple ts')%type
    end.
  (*
    [FunSem] is scoped function semantics.

    [F θ] starts from the callee-entry state, after formal parameters have been
    allocated/initialized. Primitive type parameters are bound to values.
    Aggrerate type parameters are bound to addresses, with the corresponding
    memory regions initialized by the real arguments.

    [F θ] ends at the function-return state after callee-owned parameter storage
    has been discharged.
   *)
  Definition FunSem (s : FuncSig) :=
    ParamTuple (fst s) -> program resource (RetType (snd s)).
  Definition FunEnv :=
    forall (s : FuncSig), Z -> option (FunSem s).

  Record state : Type := {
    st_mem: resource;
    st_χ: FunEnv
  }.

  Definition model := state.

  Definition expr := model -> Prop .

  Definition join : model -> model -> model -> Prop :=
    fun m1 m2 m =>
      state_join m1.(st_mem) m2.(st_mem) m.(st_mem) /\
      m.(st_χ) = m1.(st_χ) /\ m.(st_χ) = m2.(st_χ).

  Definition is_unit : model -> Prop := fun m =>
    state_empty m.(st_mem).

(* End LanguageSig. *)

Include DerivedNamesSig.

(* LogicRule <: PrimitiveRuleSig Names *)

  Theorem unit_join : forall n : model, exists u : model, is_unit u /\ join n u n.
  Proof.
    intros [r chi]. destruct (Resource.unit_join r) as [u [Hu Hj]].
    exists {| st_mem := u; st_χ := chi |}.
    split; [exact Hu |]. split; [exact Hj |]. split; reflexivity.
  Qed.

  Theorem unit_spec : forall n m u : model, is_unit u -> join n u m -> n = m.
  Proof.
    intros [n chi] [m chi'] [u chiu] Hu [Hj [Hchi _]].
    cbn in *. pose proof (Resource.unit_spec n m u Hu Hj). subst; reflexivity.
  Qed.

  Theorem join_comm : forall a b c : model, join a b c -> join b a c.
  Proof.
    intros a b c [Hj [Ha Hb]]. split; [apply Resource.join_comm; exact Hj | auto].
  Qed.

  Theorem join_assoc : forall a b c ab abc : model,
    join a b ab -> join ab c abc -> exists bc, join b c bc /\ join a bc abc.
  Proof.
    intros [a ca] [b cb] [c cc] [ab cab] [abc cabc] [H1 [H2 H3]] [H4 [H5 H6]].
    cbn in *.
    destruct (Resource.join_assoc a b c ab abc H1 H4) as [bc [Hb Habc]].
    exists {| st_mem := bc; st_χ := ca |}.
    split; (split; [assumption | cbn; split; congruence]).
  Qed.

(* End Rules. *)

Include LogicTheoremSig'.

Arguments exp {A}.

(* The following are basic definitions *)

Definition mstore (p : addr) (v : Z) : expr :=
  fun st => Resource.mstore p v st.(st_mem).
Definition mstore_noninit (p : addr) : expr :=
  fun st => Resource.mstore_noninit p st.(st_mem).

Theorem mstore_mstore_noninit : forall p v st,
  mstore p v st -> mstore_noninit p st.
Proof. intros; eapply Resource.mstore_mstore_noninit; eauto. Qed.

Theorem mstore_eqm : forall p v v', Byte.eqm v v' ->
  derivable1 (mstore p v) (mstore p v').
Proof. intros p v v' H st; apply Resource.mstore_eqm; exact H. Qed.

Theorem dup_mstore_noninit : forall p,
  derivable1 (sepcon (mstore_noninit p) (mstore_noninit p)) (coq_prop False).
Proof.
  intros p st [l [r [[Hj _] [Hl Hr]]]].
  apply (Resource.dup_mstore_noninit p st.(st_mem)).
  exists l.(st_mem), r.(st_mem). auto.
Qed.

Definition at_states (P : STS_state -> Prop) : expr :=
  fun st => Resource.at_states P st.(st_mem).
Definition has_tokens (P : TokenSet) : expr :=
  fun st => Resource.has_tokens P st.(st_mem).

Definition Assertion : Type := expr.

Definition Spec (s : FuncSig) : Type :=
  FunSem s -> Assertion.

Definition HoareExpr_raw {R : Type}
  (P : Assertion) (c : program resource R) (Q : R -> Assertion) : Assertion :=
  fun st =>
    Hoare
      (fun m => P {| st_mem := m; st_χ := st.(st_χ) |})
      c
      (fun r m => Q r {| st_mem := m; st_χ := st.(st_χ) |}).

(* A function specification preserves every disjoint frame. *)
Definition HoareExpr {R : Type}
  (P : Assertion) (c : program resource R) (Q : R -> Assertion) : Assertion :=
  fun st => forall frame : Assertion,
    HoareExpr_raw (sepcon P frame) c (fun r => sepcon (Q r) frame) st.

Definition func_ptr_spec {s : FuncSig}
  (f : Z) (S : Spec s) : Assertion :=
  andp (coq_prop (f <> NULL))
  (fun st => exists F,
    st.(st_χ) s f = Some F /\
    S F st).

Lemma func_ptr_spec_mono {s : FuncSig}
  (f : Z) (S1 S2 : Spec s) :
  (forall F, derivable1 (S1 F) (S2 F)) ->
  derivable1 (func_ptr_spec f S1) (func_ptr_spec f S2).
Proof.
  intros HS st [Hnonzero [F [Hlookup HF]]].
  split; [exact Hnonzero |].
  exists F. split; [exact Hlookup |].
  exact (HS F st HF).
Qed.

Instance func_ptr_spec_derivable1_Proper {s : FuncSig} :
  Proper (eq ==> (pointwise_relation (FunSem s) derivable1) ==> derivable1)
    (@func_ptr_spec s).
Proof.
  intros f1 f2 <- S1 S2 HS.
  apply func_ptr_spec_mono. exact HS.
Qed.

Definition HoareFun (s : FuncSig)
  (P : ParamTuple (fst s) -> Assertion)
  (Q : ParamTuple (fst s) -> RetType (snd s) -> Assertion)
    : Spec s := fun F =>
  allp _ (fun θ : ParamTuple (fst s) =>
    HoareExpr (P θ) (F θ) (Q θ)).

Lemma HoareExpr_corable {R : Type}
  (P : Assertion) (c : program resource R) (Q : R -> Assertion) :
  corable (HoareExpr P c Q).
Proof.
  unfold corable, HoareExpr, HoareExpr_raw, join.
  intros [m1 χ1] [m2 χ2] [m χ] [_ [Hχ1 _]].
  cbn in *.
  subst χ1.
  split; auto.
Qed.

Lemma HoareFun_corable {s : FuncSig}
  (P : ParamTuple (fst s) -> Assertion)
  (Q : ParamTuple (fst s) -> RetType (snd s) -> Assertion)
  (F : FunSem s) :
  corable (HoareFun s P Q F).
Proof.
  unfold corable, HoareFun.
  intros st1 st2 st Hjoin.
  split; intros HF θ.
  - apply (proj1 (HoareExpr_corable (P θ) (F θ) (Q θ) st1 st2 st Hjoin)).
    apply HF.
  - apply (proj2 (HoareExpr_corable (P θ) (F θ) (Q θ) st1 st2 st Hjoin)).
    apply HF.
Qed.

Lemma func_ptr_spec_corable {s : FuncSig}
  (f : Z) (S : Spec s) :
  (forall F, corable (S F)) ->
  corable (func_ptr_spec f S).
Proof.
  intros HS.
  apply corable_andp. 1: apply corable_coq_prop.
  unfold corable, func_ptr_spec.
  intros st1 st2 st Hjoin.
  pose proof Hjoin as Hjoin_χ.
  unfold join in Hjoin_χ.
  destruct Hjoin_χ as [_ [Hχ1 _]].
  split; intros [F [Hlookup HF]]; exists F; split.
  - rewrite Hχ1.
    exact Hlookup.
  - apply (proj1 (HS F st1 st2 st Hjoin)).
    exact HF.
  - rewrite <- Hχ1.
    exact Hlookup.
  - apply (proj2 (HS F st1 st2 st Hjoin)).
    exact HF.
Qed.

Lemma allp_corable {A : Type} (P : A -> Assertion) :
  (forall a, corable (P a)) ->
  corable (allp A P).
Proof.
  unfold corable, allp.
  intros HP st1 st2 st Hjoin.
  split; intros H a.
  - apply (proj1 (HP a st1 st2 st Hjoin)).
    apply H.
  - apply (proj2 (HP a st1 st2 st Hjoin)).
    apply H.
Qed.

Lemma func_ptr_spec_nonzero {s : FuncSig} (f : Z) (S : Spec s) :
  derivable1 (func_ptr_spec f S) (coq_prop (f <> NULL)).
Proof.
  unfold func_ptr_spec.
  apply derivable1_andp_elim1.
Qed.

Lemma func_ptr_spec_nonzero' {s : FuncSig} (f : Z) (S : Spec s) :
  derivable1 (func_ptr_spec f S) (andp (coq_prop (f <> NULL)) (func_ptr_spec f S)).
Proof.
  apply derivable1s_andp_intros.
  - apply func_ptr_spec_nonzero.
  - reflexivity.
Qed.

Instance HoareExpr_raw_mono {R} :
  Proper (derivable1 --> eq ==> (pointwise_relation R derivable1) ==> derivable1) HoareExpr_raw.
Proof.
  unfold Proper, respectful, HoareExpr_raw.
  intros P1 P2 HP F _ <- Q1 Q2 HQ.
  hnf. intros m H.
  split.
  - destruct H as [H _].
    intros a σ1 σ2 HP2 HF. apply HQ. apply (H a σ1 σ2); auto.
  - destruct H as [_ H].
    intros σ HP2. apply (H σ). apply HP. apply HP2.
Qed.

Instance HoareExpr_mono {R} :
  Proper (derivable1 --> eq ==> (pointwise_relation R derivable1) ==> derivable1) HoareExpr.
Proof.
  unfold Proper, respectful.
  intros P1 P2 HP c _ <- Q1 Q2 HQ st H frame.
  assert (HPframe : derivable1 (sepcon P2 frame) (sepcon P1 frame)).
  { apply derivable1_sepcon_mono; [exact HP | reflexivity]. }
  assert (HQframe : pointwise_relation R derivable1
    (fun a => sepcon (Q1 a) frame) (fun a => sepcon (Q2 a) frame)).
  { intros a. apply derivable1_sepcon_mono; [apply HQ | reflexivity]. }
  exact (HoareExpr_raw_mono _ _ HPframe c c eq_refl _ _ HQframe st (H frame)).
Qed.

Lemma HoareExpr_exists {A R} : forall P (Q : R -> _) F,
  logic_equiv
    (HoareExpr (exp P) F Q)
    (allp _ (fun a : A => HoareExpr (P a) F Q)).
Proof.
  intros P Q F.
  split.
  - intros st H x frame.
    specialize (H frame).
    unfold HoareExpr_raw in *.
    eapply Hoare_cons_pre; [| exact H].
    intros m [st1 [st2 [Hjoin [HP HR]]]].
    exists st1, st2. split; [exact Hjoin |].
    split; [exists x; exact HP | exact HR].
  - intros st H frame.
    unfold HoareExpr_raw.
    split.
    + intros a m1 m2 [st1 [st2 [Hjoin [[x HP] HR]]]] Hrun.
      apply (proj1 (H x frame) a m1 m2); [| exact Hrun].
      exists st1, st2. auto.
    + intros m [st1 [st2 [Hjoin [[x HP] HR]]]] Herr.
      apply (proj2 (H x frame) m); [| exact Herr].
      exists st1, st2. auto.
Qed.

Lemma HoareExpr_forget_frame {A}
  (P : Assertion) (c : program resource A) (Q : A -> Assertion) :
  derivable1 (HoareExpr P c Q) (HoareExpr_raw P c Q).
Proof.
  intros st H.
  assert (HQ : pointwise_relation A derivable1
    (fun a => sepcon (Q a) emp) Q).
  { intros a. apply derivable1_sepcon_emp_l. }
  exact (HoareExpr_raw_mono _ _ (derivable1_sepcon_emp_r P)
    c c eq_refl _ _ HQ st (H emp)).
Qed.

Lemma frame_rule_sound {A}
  (c : program resource A) (P : Assertion) (Q : A -> Assertion) (R : Assertion) :
  derivable1
    (HoareExpr P c Q)
    (HoareExpr (sepcon P R) c (fun a => sepcon (Q a) R)).
Proof.
  intros st H frame.
  assert (HP : derivable1 (sepcon (sepcon P R) frame) (sepcon P (sepcon R frame))).
  { apply (proj2 (logic_equiv_sepcon_assoc P R frame)). }
  assert (HQ : pointwise_relation A derivable1
    (fun a => sepcon (Q a) (sepcon R frame))
    (fun a => sepcon (sepcon (Q a) R) frame)).
  { intros a. apply derivable1_sepcon_assoc1. }
  exact (HoareExpr_raw_mono _ _ HP c c eq_refl _ _ HQ st (H (sepcon R frame))).
Qed.

Lemma HoareFun_exists {A s} : forall P Q F,
  logic_equiv
    (HoareFun s (fun θ => exp (fun a : A => P a θ)) Q F)
    (allp _ (fun a => HoareFun s (P a) Q F)).
Proof.
  intros.
  unfold HoareFun.
  split.
  - apply derivable1s_allp_r. intros a.
    apply derivable1s_allp_r. intros θ.
    apply (derivable1s_allp_l _ _ _ θ).
    rewrite HoareExpr_exists.
    apply (derivable1s_allp_l _ _ _ a).
    reflexivity.
  - apply derivable1s_allp_r. intros θ.
    rewrite HoareExpr_exists.
    apply derivable1s_allp_r. intros a.
    apply (derivable1s_allp_l _ _ _ a).
    apply (derivable1s_allp_l _ _ _ θ).
    reflexivity.
Qed.

Definition resource_incl (r1 r2 : resource) : Prop :=
  exists frame, state_join r1 frame r2.

Definition safety_mono {A} (c : program resource A) : Prop :=
  forall m1,
    ~ c.(MonadErr.err) m1 ->
    forall m2,
      resource_incl m1 m2 ->
      ~ c.(MonadErr.err) m2.

Definition frame_property {A} (c : program resource A) : Prop :=
  forall m a m',
    c.(MonadErr.nrm) m a m' ->
    forall m1 m2,
      state_join m1 m2 m ->
      ~ c.(MonadErr.err) m1 ->
      exists m1',
        state_join m1' m2 m' /\
        c.(MonadErr.nrm) m1 a m1'.

Definition frame_properties {A} (c : program resource A) : Prop :=
  safety_mono c /\ frame_property c.

Definition funsem_frame_properties {s} (F : FunSem s) : Prop :=
  forall θ, frame_properties (F θ).

Lemma HoareExpr_raw_frame_rule {A}
  (c : program resource A) (P : Assertion) (Q : A -> Assertion) (R : Assertion) :
  frame_properties c ->
  derivable1
    (HoareExpr_raw P c Q)
    (HoareExpr_raw (sepcon P R) c (fun a => sepcon (Q a) R)).
Proof.
  intros [Hmono Hframe] [m χ] [Hnrm Herr].
  unfold HoareExpr_raw in *; cbn in *.
  split.
  - intros a m0 m' Hsep Hrun.
    unfold sepcon, join in Hsep.
    destruct Hsep as [st1 [st2 [Hjoin [HP HR]]]].
    destruct st1 as [m1 χ1], st2 as [m2 χ2].
    cbn in Hjoin, HP, HR.
    destruct Hjoin as [Hjoin [Hχ1 Hχ2]].
    subst χ1; subst χ2.
    assert (Hsafe1 : ~ c.(MonadErr.err) m1).
    { intros Herr1. eapply Herr; eauto. }
    destruct (Hframe m0 a m' Hrun m1 m2 Hjoin Hsafe1)
      as [m1' [Hjoin' Hrun']].
    unfold sepcon, join.
    exists {| st_mem := m1'; st_χ := χ |},
      {| st_mem := m2; st_χ := χ |}.
    cbn.
    split.
    + split; [exact Hjoin' |].
      split; reflexivity.
    + split.
      * eapply Hnrm; eauto.
      * exact HR.
  - intros m0 Hsep Herr_big.
    unfold sepcon, join in Hsep.
    destruct Hsep as [st1 [st2 [Hjoin [HP _]]]].
    destruct st1 as [m1 χ1], st2 as [m2 χ2].
    cbn in Hjoin, HP.
    destruct Hjoin as [Hjoin [Hχ1 Hχ2]].
    subst χ1; subst χ2.
    assert (Hsafe1 : ~ c.(MonadErr.err) m1).
    { intros Herr1. eapply Herr; eauto. }
    specialize (Hmono m1 Hsafe1 m0 (ex_intro _ m2 Hjoin)).
    contradiction.
Qed.

Lemma HoareExpr_of_raw {A}
  (P : Assertion) (c : program resource A) (Q : A -> Assertion) :
  frame_properties c ->
  derivable1 (HoareExpr_raw P c Q) (HoareExpr P c Q).
Proof.
  intros Hlocal st H frame.
  exact (HoareExpr_raw_frame_rule c P Q frame Hlocal st H).
Qed.

Lemma HoareFun_ramification : forall s P_base Q_base P_derived Q_derived,
  (forall θ : ParamTuple (fst s),
    derivable1
      (P_derived θ)
      (sepcon
        (P_base θ)
        (allp _ (fun r : RetType (snd s) => wand (Q_base θ r) (Q_derived θ r))))) ->
  forall F : FunSem s,
    derivable1
      (HoareFun s P_base Q_base F)
      (HoareFun s P_derived Q_derived F).
Proof.
  intros s P_base Q_base P_derived Q_derived Hram F χ HF θ.
  specialize (Hram θ).
  assert (Hpost :
    pointwise_relation _ derivable1
    (fun r => sepcon (Q_base θ r)
      (allp _ (fun r0 : RetType (snd s) => wand (Q_base θ r0) (Q_derived θ r0))))
    (Q_derived θ)).
  {
    intros r.
    rewrite derivable1_sepcon_comm.
    rewrite derivable1s_wand_sepcon_adjoint.
    eapply (derivable1s_allp_l _ _ _ r).
    reflexivity.
  }
  pose proof (frame_rule_sound (F θ) (P_base θ) (Q_base θ)
    (allp _ (fun r : RetType (snd s) => wand (Q_base θ r) (Q_derived θ r)))
    χ (HF θ)) as Hframed.
  exact (HoareExpr_mono _ _ Hram (F θ) (F θ) eq_refl _ _ Hpost χ Hframed).
Qed.

Lemma HoareFun_conseq : forall s P_base Q_base P_derived Q_derived,
  (forall θ, derivable1 (P_derived θ) (P_base θ)) ->
  (forall θ r, derivable1 (Q_base θ r) (Q_derived θ r)) ->
  forall F : FunSem s,
    derivable1
      (HoareFun s P_base Q_base F)
      (HoareFun s P_derived Q_derived F).
Proof.
  intros * HP HQ F χ HF θ.
  exact (HoareExpr_mono _ _ (HP θ) (F θ) (F θ) eq_refl _ _ (HQ θ) χ (HF θ)).
Qed.

Definition func_ptr_hoare (f : Z) (s : FuncSig) P Q : Assertion :=
  func_ptr_spec f (HoareFun s P Q).

Lemma func_ptr_hoare_corable {s : FuncSig}
  (f : Z)
  (P : ParamTuple (fst s) -> Assertion)
  (Q : ParamTuple (fst s) -> RetType (snd s) -> Assertion) :
  corable (func_ptr_hoare f s P Q).
Proof.
  unfold func_ptr_hoare.
  apply func_ptr_spec_corable.
  intros F.
  apply HoareFun_corable.
Qed.

Include IterSepconLibSig.
End CSL.

Definition naive_S : STS := {|
  token := False;
  STS_state := False;
  Transition := fun _ _ => False;
  InvownedToken := fun _ _ => False;
|}.

Module STS_naive <: STS_def.
  Definition sts := naive_S.
End STS_naive.
