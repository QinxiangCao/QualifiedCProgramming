From SimpleC.Verification Require Import VCPrelude.
From AUXLib Require Import Idents.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_goal.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_proof_auto.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib.
Local Open Scope sac.

Lemma proof_of_P1004_safety_wit_96_split_goal_1 : P1004_safety_wit_96_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_96_split_goal_2 : P1004_safety_wit_96_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_96 : P1004_safety_wit_96.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_96_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_96_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_103_split_goal_1 : P1004_safety_wit_103_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_103_split_goal_2 : P1004_safety_wit_103_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_103 : P1004_safety_wit_103.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_103_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_103_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_110_split_goal_1 : P1004_safety_wit_110_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_110_split_goal_2 : P1004_safety_wit_110_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_110 : P1004_safety_wit_110.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_110_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_110_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_117_split_goal_1 : P1004_safety_wit_117_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_117_split_goal_2 : P1004_safety_wit_117_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  match goal with |- context [Znth ?a values 0 + Znth ?b g 0] =>
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH36 ltac:(lia)) as Hvl;
    pose proof (forall_lookup__first_add_safety_a _ values 0 a PreH37 ltac:(lia)) as Hvu;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH33 ltac:(lia)) as Hgl;
    pose proof (forall_lookup__first_add_safety_a _ g 0 b PreH34 ltac:(lia)) as Hgu
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_117 : P1004_safety_wit_117.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_117_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_117_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_124_split_goal_1 : P1004_safety_wit_124_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_124_split_goal_2 : P1004_safety_wit_124_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_124 : P1004_safety_wit_124.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_124_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_124_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_131_split_goal_1 : P1004_safety_wit_131_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_131_split_goal_2 : P1004_safety_wit_131_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_131 : P1004_safety_wit_131.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_131_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_131_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_138_split_goal_1 : P1004_safety_wit_138_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_138_split_goal_2 : P1004_safety_wit_138_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_138 : P1004_safety_wit_138.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_138_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_138_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_145_split_goal_1 : P1004_safety_wit_145_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_145_split_goal_2 : P1004_safety_wit_145_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  pose proof (znth_bound__first_add_safety_b g 30 (((i-1)*n+j)-1)
    ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hg.
  match goal with
  | |- context [Znth ?pos values 0] =>
    pose proof (znth_bound__first_add_safety_b values 1020 pos
      ltac:(lia) ltac:(assumption) ltac:(assumption)) as Hv
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_145 : P1004_safety_wit_145.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_145_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_145_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_152_split_goal_1 : P1004_safety_wit_152_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_152_split_goal_2 : P1004_safety_wit_152_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_152 : P1004_safety_wit_152.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P1004_safety_wit_152_split_goal_1.
 - Goal_apply proof_of_P1004_safety_wit_152_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_159_split_goal_1 : P1004_safety_wit_159_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_159_split_goal_2 : P1004_safety_wit_159_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_159 : P1004_safety_wit_159.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P1004_safety_wit_159_split_goal_1.
 - Goal_apply proof_of_P1004_safety_wit_159_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_166_split_goal_1 : P1004_safety_wit_166_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_166_split_goal_2 : P1004_safety_wit_166_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_166 : P1004_safety_wit_166.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P1004_safety_wit_166_split_goal_1.
 - Goal_apply proof_of_P1004_safety_wit_166_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_173_split_goal_1 : P1004_safety_wit_173_split_goal_1.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_173_split_goal_2 : P1004_safety_wit_173_split_goal_2.
Proof.
 LLM_pre_process ltac:(lia || int_auto).
 dump_pre_spatial.
 repeat match goal with
 | |- context [Znth ?idx ?ls 0] =>
   let H := fresh "Hbound" in
   assert (H : 0 <= Znth idx ls 0 <= 1020 \/ 0 <= Znth idx ls 0 <= 30)
     by (first [left; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption] | right; apply Znth_bounds__second_add_safety_a; [lia | assumption | assumption]]);
   let z := fresh "z" in remember (Znth idx ls 0) as z in *;
   destruct H
 end;
 int_auto.
Qed.

Lemma proof_of_P1004_safety_wit_173 : P1004_safety_wit_173.
Proof.
 aggressive_pre_process.
 - Goal_apply proof_of_P1004_safety_wit_173_split_goal_1.
 - Goal_apply proof_of_P1004_safety_wit_173_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_180_split_goal_1 : P1004_safety_wit_180_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_180_split_goal_2 : P1004_safety_wit_180_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_180 : P1004_safety_wit_180.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_180_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_180_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_187_split_goal_1 : P1004_safety_wit_187_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_187_split_goal_2 : P1004_safety_wit_187_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_187 : P1004_safety_wit_187.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_187_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_187_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_194_split_goal_1 : P1004_safety_wit_194_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_194_split_goal_2 : P1004_safety_wit_194_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_194 : P1004_safety_wit_194.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_194_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_194_split_goal_2.
Qed. 

Lemma proof_of_P1004_safety_wit_201_split_goal_1 : P1004_safety_wit_201_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_201_split_goal_2 : P1004_safety_wit_201_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  repeat match goal with
  | |- context [Znth ?idx ?xs 0] =>
    let Lo := fresh "Lo" in let Hi := fresh "Hi" in
    assert (Lo : 0 <= Znth idx xs 0) by
      (apply forall_Znth_default__second_add_safety_b; [assumption | lia]);
    let B := fresh "B" in
    match goal with
    | H : Forall (Z.ge ?b) xs |- _ =>
      assert (Hi : b >= Znth idx xs 0) by
        (apply forall_Znth_default__second_add_safety_b; [exact H | lia])
    end;
    generalize dependent (Znth idx xs 0); intros
  end.
  lia.
Qed.

Lemma proof_of_P1004_safety_wit_201 : P1004_safety_wit_201.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_safety_wit_201_split_goal_1.
  - Goal_apply proof_of_P1004_safety_wit_201_split_goal_2.
Qed. 

Lemma proof_of_P1004_entail_wit_1 : P1004_entail_wit_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  assert (Hseg : forall (k:nat) a lo hi, hi-lo=Z.of_nat k ->
    IntArray.seg_shape a lo hi |-- EX xs, IntArray.seg a lo hi xs).
  { induction k; intros a lo hi Heq.
    - assert (hi=lo) by lia. subst hi.
      sep_apply (proj1 (IntArray.seg_shape_empty a lo)).
      Exists (@nil Z).
      sep_apply_r_atomic (proj2 (IntArray.seg_empty a lo lo)).
      split_pure_spatial; [cancel|dump_pre_spatial; reflexivity].
    - sep_apply (proj1 (IntArray.seg_shape_unfold a lo hi ltac:(lia))).
      Intros value.
      sep_apply (IHk a (lo+1) hi ltac:(lia)).
      Intros xs.
      Exists (value::xs).
      sep_apply_r_atomic (proj2 (IntArray.seg_unfold a lo hi xs value)).
      cancel. }
  sep_apply (IntArray.full_shape_to_seg_shape dp ((n+1)*(n+1)*(n+1)*(n+1))).
  sep_apply (Hseg (Z.to_nat ((n+1)*(n+1)*(n+1)*(n+1))) dp 0 ((n+1)*(n+1)*(n+1)*(n+1)) ltac:(lia)).
  Intros table.
  sep_apply (IntArray.seg_to_full dp 0 ((n+1)*(n+1)*(n+1)*(n+1)) table).
  rewrite Z.mul_0_l, Z.add_0_r, Z.sub_0_r.
  Exists table.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try nia.
  unfold sublist; simpl. constructor.
Qed. 

Lemma proof_of_P1004_entail_wit_2_split_goal_1 : P1004_entail_wit_2_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  apply zero_prefix_write__initialization; assumption.
Qed.

Lemma proof_of_P1004_entail_wit_2 : P1004_entail_wit_2.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1004_entail_wit_2_split_goal_1.
Qed. 

Lemma proof_of_P1004_entail_wit_3_split_goal_1 : P1004_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_3_split_goal_2 : P1004_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_3_split_goal_3 : P1004_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_3 : P1004_entail_wit_3.
Proof.
  LLM_pre_process ltac:(lia || nia || int_auto).
  prop_apply_p (IntArray.full_Zlength dp size table).
  Intros_p Hlen.
  assert (Ht : t = size) by lia.
  rewrite (sublist_self table t ltac:(lia)) in PreH12.
  Exists table.
  split_pure_spatial; [cancel|].
  split_pures; dump_pre_spatial; try assumption; try lia.
  - subst w size.
    replace (1 * (n+1)) with (n+1) by ring.
    apply (grid_zero_start__initialization n g table); assumption.
  - apply Forall_forall. intros v Hv.
    pose proof (proj1 (Forall_forall (Z.eq 0) table) PreH12 v Hv) as Hz. change (0 = v) in Hz. lia.
  - apply Forall_forall. intros v Hv.
    pose proof (proj1 (Forall_forall (Z.eq 0) table) PreH12 v Hv) as Hz. change (0 = v) in Hz. lia.
Qed. 

Lemma proof_of_P1004_entail_wit_7_split_goal_1 : P1004_entail_wit_7_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_2 : P1004_entail_wit_7_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_3 : P1004_entail_wit_7_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_4 : P1004_entail_wit_7_split_goal_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_5 : P1004_entail_wit_7_split_goal_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_6 : P1004_entail_wit_7_split_goal_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7_split_goal_7 : P1004_entail_wit_7_split_goal_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  destruct (small_n__index_and_control n ltac:(lia)) as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]; lia.
Qed.

Lemma proof_of_P1004_entail_wit_7 : P1004_entail_wit_7.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_3.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_4.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_5.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_6.
  - Goal_apply proof_of_P1004_entail_wit_7_split_goal_7.
Qed. 

Lemma proof_of_P1004_entail_wit_8_1_split_goal_1 : P1004_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_1_split_goal_2 : P1004_entail_wit_8_1_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_1_split_goal_3 : P1004_entail_wit_8_1_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_1 : P1004_entail_wit_8_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_2_split_goal_1 : P1004_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_2_split_goal_2 : P1004_entail_wit_8_2_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_2_split_goal_3 : P1004_entail_wit_8_2_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_2 : P1004_entail_wit_8_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_3_split_goal_1 : P1004_entail_wit_8_3_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_3_split_goal_2 : P1004_entail_wit_8_3_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_3_split_goal_3 : P1004_entail_wit_8_3_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_3 : P1004_entail_wit_8_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_4_split_goal_1 : P1004_entail_wit_8_4_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_4_split_goal_2 : P1004_entail_wit_8_4_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_4_split_goal_3 : P1004_entail_wit_8_4_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_4 : P1004_entail_wit_8_4.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_5_split_goal_1 : P1004_entail_wit_8_5_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_5_split_goal_2 : P1004_entail_wit_8_5_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_5_split_goal_3 : P1004_entail_wit_8_5_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_5 : P1004_entail_wit_8_5.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_6_split_goal_1 : P1004_entail_wit_8_6_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_6_split_goal_2 : P1004_entail_wit_8_6_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_6_split_goal_3 : P1004_entail_wit_8_6_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_6 : P1004_entail_wit_8_6.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_7_split_goal_1 : P1004_entail_wit_8_7_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_7_split_goal_2 : P1004_entail_wit_8_7_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_7_split_goal_3 : P1004_entail_wit_8_7_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_7 : P1004_entail_wit_8_7.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_8_split_goal_1 : P1004_entail_wit_8_8_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_8_split_goal_2 : P1004_entail_wit_8_8_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_8_split_goal_3 : P1004_entail_wit_8_8_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_8 : P1004_entail_wit_8_8.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_9_split_goal_1 : P1004_entail_wit_8_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_9_split_goal_2 : P1004_entail_wit_8_9_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_9_split_goal_3 : P1004_entail_wit_8_9_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_9 : P1004_entail_wit_8_9.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_8_9_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_8_9_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_8_9_split_goal_3.
Qed. 

Lemma proof_of_P1004_entail_wit_8_10_split_goal_1 : P1004_entail_wit_8_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_10_split_goal_2 : P1004_entail_wit_8_10_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_10_split_goal_3 : P1004_entail_wit_8_10_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_10 : P1004_entail_wit_8_10.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_8_10_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_8_10_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_8_10_split_goal_3.
Qed. 

Lemma proof_of_P1004_entail_wit_8_11_split_goal_1 : P1004_entail_wit_8_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  exfalso.
  pose proof (branch11_false__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36 PreH37 PreH34) as HF.
  cbn zeta in HF.
  apply HF.
  - replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+(i-1))*(n+1)+j)
      with (((((i-1)*(n+1)+j)*(n+1)+i)-1)*(n+1)+j) by ring.
    exact PreH4.
  - replace (((i*(n+1)+(j-1))*(n+1)+i)*(n+1)+(j-1))
      with (((((i*(n+1)+j)-1)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    exact PreH2.
Qed.

Lemma proof_of_P1004_entail_wit_8_11_split_goal_2 : P1004_entail_wit_8_11_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  exfalso.
  pose proof (branch11_false__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36 PreH37 PreH34) as HF.
  cbn zeta in HF.
  apply HF.
  - replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+(i-1))*(n+1)+j)
      with (((((i-1)*(n+1)+j)*(n+1)+i)-1)*(n+1)+j) by ring.
    exact PreH4.
  - replace (((i*(n+1)+(j-1))*(n+1)+i)*(n+1)+(j-1))
      with (((((i*(n+1)+j)-1)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    exact PreH2.
Qed.

Lemma proof_of_P1004_entail_wit_8_11_split_goal_3 : P1004_entail_wit_8_11_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  exfalso.
  pose proof (branch11_false__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36 PreH37 PreH34) as HF.
  cbn zeta in HF.
  apply HF.
  - replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+(i-1))*(n+1)+j)
      with (((((i-1)*(n+1)+j)*(n+1)+i)-1)*(n+1)+j) by ring.
    exact PreH4.
  - replace (((i*(n+1)+(j-1))*(n+1)+i)*(n+1)+(j-1))
      with (((((i*(n+1)+j)-1)*(n+1)+i)*(n+1)+j)-1) by ring.
    replace ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1))
      with (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) by ring.
    exact PreH2.
Qed.

Lemma proof_of_P1004_entail_wit_8_11 : P1004_entail_wit_8_11.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_8_11_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_8_11_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_8_11_split_goal_3.
Qed. 

Lemma proof_of_P1004_entail_wit_8_12_split_goal_1 : P1004_entail_wit_8_12_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_12_split_goal_2 : P1004_entail_wit_8_12_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_12_split_goal_3 : P1004_entail_wit_8_12_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_12 : P1004_entail_wit_8_12.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_13_split_goal_1 : P1004_entail_wit_8_13_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_13_split_goal_2 : P1004_entail_wit_8_13_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_13_split_goal_3 : P1004_entail_wit_8_13_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_13 : P1004_entail_wit_8_13.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_8_13_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_8_13_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_8_13_split_goal_3.
Qed. 

Lemma proof_of_P1004_entail_wit_8_14_split_goal_1 : P1004_entail_wit_8_14_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_14_split_goal_2 : P1004_entail_wit_8_14_split_goal_2.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_14_split_goal_3 : P1004_entail_wit_8_14_split_goal_3.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y=j) by lia.
  subst x y w.
  pose proof (cross_equal__impossible_shared_branches n g values i j
    ltac:(lia) ltac:(lia) ltac:(lia) PreH36) as HC.
  assert (HE :
    Znth (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1) values 0 =
    Znth (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j) values 0).
  { replace (((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+j)-1)
      with ((((i-1)*(n+1)+j)*(n+1)+i)*(n+1)+(j-1)) by ring.
    replace (((((i*(n+1)+j)-1)*(n+1)+i)-1)*(n+1)+j)
      with (((i*(n+1)+(j-1))*(n+1)+(i-1))*(n+1)+j) by ring.
    exact HC. }
  lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_14 : P1004_entail_wit_8_14.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_entail_wit_8_14_split_goal_1.
  - Goal_apply proof_of_P1004_entail_wit_8_14_split_goal_2.
  - Goal_apply proof_of_P1004_entail_wit_8_14_split_goal_3.
Qed. 

Lemma proof_of_P1004_entail_wit_8_15_split_goal_1 : P1004_entail_wit_8_15_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_15_split_goal_2 : P1004_entail_wit_8_15_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_15_split_goal_3 : P1004_entail_wit_8_15_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_15 : P1004_entail_wit_8_15.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_16_split_goal_1 : P1004_entail_wit_8_16_split_goal_1.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_16_split_goal_2 : P1004_entail_wit_8_16_split_goal_2.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_16_split_goal_3 : P1004_entail_wit_8_16_split_goal_3.
Proof. Abort.

Lemma proof_of_P1004_entail_wit_8_16 : P1004_entail_wit_8_16.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  replace (((((i-1)*(n+1)+j)*(n+1)+x)-1)*(n+1)+y)
    with ((((i-1)*(n+1)+j)*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+y-1)
    with ((((i-1)*(n+1)+j)*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  replace ((((i*(n+1)+j-1)*(n+1)+x-1)*(n+1))+y)
    with (((i*(n+1)+(j-1))*(n+1)+(x-1))*(n+1)+y) in * by ring.
  replace (((i*(n+1)+j-1)*(n+1)+x)*(n+1)+y-1)
    with (((i*(n+1)+(j-1))*(n+1)+x)*(n+1)+(y-1)) in * by ring.
  lazymatch goal with
  | |- ?pre |-- _ =>
    lazymatch pre with
    | context[IntArray.full dp ?sz (replace_Znth ?idx ?value values)] =>
      let best := lazymatch value with
        | (?b + Znth _ g 0) + Znth _ g 0 => b
        | ?b + Znth _ g 0 => b
        end in
      prop_apply_p (IntArray.full_Zlength dp sz (replace_Znth idx value values));
      Intros_p Hvalueslen;
      rewrite Zlength_replace_Znth in Hvalueslen;
      prop_apply_p (IntArray.full_Zlength grid (n*n) g);
      Intros_p Hgridlen;
      pose proof (table_transition_write__synchronized_transitions n g values
        i j x y best ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
        ltac:(lia) Hgridlen Hvalueslen ltac:(eassumption) ltac:(eassumption)
        ltac:(eassumption) ltac:(eassumption)) as Hwrite;
      cbn zeta in Hwrite;
      specialize (Hwrite ltac:(eassumption));
      cbv beta in Hwrite;
      specialize (Hwrite ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(auto));
      destruct (Z.eq_dec i x) as [Hequal|Hdifferent];
      try contradiction;
      rewrite ?Z.add_0_r in Hwrite;
      replace (((i*(n+1)+j)*(n+1)+x)*(n+1)+y+1)
        with (((i*(n+1)+j)*(n+1)+x)*(n+1)+(y+1)) in Hwrite by ring;
      Exists (replace_Znth idx value values);
      split_pure_spatial; [cancel|];
      split_pures; dump_pre_spatial; try assumption; try lia; tauto
    end
  end.
Qed. 

Lemma proof_of_P1004_entail_wit_8_17_split_goal_1 : P1004_entail_wit_8_17_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w.
  eapply skip_unsynchronized__index_and_control; eauto; lia.
Qed.

Lemma proof_of_P1004_entail_wit_8_17 : P1004_entail_wit_8_17.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1004_entail_wit_8_17_split_goal_1.
Qed. 

Lemma proof_of_P1004_entail_wit_9_split_goal_1 : P1004_entail_wit_9_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (y = n+1) by lia. subst y w.
  eapply skip_y__index_and_control; eauto; lia.
Qed.

Lemma proof_of_P1004_entail_wit_9 : P1004_entail_wit_9.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1004_entail_wit_9_split_goal_1.
Qed. 

Lemma proof_of_P1004_entail_wit_10_split_goal_1 : P1004_entail_wit_10_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (x = n+1) by lia. subst x w.
  eapply skip_x__index_and_control; eauto; lia.
Qed.

Lemma proof_of_P1004_entail_wit_10 : P1004_entail_wit_10.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1004_entail_wit_10_split_goal_1.
Qed. 

Lemma proof_of_P1004_entail_wit_11_split_goal_1 : P1004_entail_wit_11_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  assert (j = n+1) by lia. subst j w.
  eapply skip_j__index_and_control; eauto; lia.
Qed.

Lemma proof_of_P1004_entail_wit_11 : P1004_entail_wit_11.
Proof.
  aggressive_pre_process.
  Goal_apply proof_of_P1004_entail_wit_11_split_goal_1.
Qed. 

Lemma proof_of_P1004_return_wit_1_split_goal_1 : P1004_return_wit_1_split_goal_1.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  dump_pre_spatial.
  unfold GridTableProgress in *.
  match goal with H : forall i j x y : Z, _ |- _ =>
    specialize (H n n n n ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia));
    destruct H as [_ H]; apply H
  end.
  subst w. assert (i = n + 1) by lia. subst i.
  repeat split; try lia; nia.
Qed.

Lemma proof_of_P1004_return_wit_1_split_goal_spatial : P1004_return_wit_1_split_goal_spatial.
Proof.
  LLM_pre_process ltac:(lia || int_auto).
  subst w size.
  sep_apply (IntArray.full_to_full_shape dp
    ((n+1)*(n+1)*(n+1)*(n+1)) values).
  cancel.
Qed.

Lemma proof_of_P1004_return_wit_1 : P1004_return_wit_1.
Proof.
  aggressive_pre_process.
  - Goal_apply proof_of_P1004_return_wit_1_split_goal_spatial.
  - Goal_apply proof_of_P1004_return_wit_1_split_goal_1.
Qed. 

