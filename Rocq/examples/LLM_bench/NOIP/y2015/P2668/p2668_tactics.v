From SimpleC.Verification Require Export VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2015.P2668 Require Export p2668_lib p2668_goal p2668_progress p2668_move_order.
Import naive_C_Rules.
Local Open Scope sac.
Local Open Scope Z_scope.

Ltac use_hand_size :=
  match goal with H : hand ?cards |- length ?cards = 15%nat => exact (proj1 H) end.

Ltac card_bound :=
  match goal with
  | H : hand ?cards |- context [Znth ?index ?cards 0] =>
      let Hr := fresh "Hindex" in
      assert (Hr : 0 <= index < 15) by lia;
      let Hb := fresh "Hcardmax" in
      let Hn := fresh "Hcardmin" in
      pose proof (hand_card_upper4 cards index H Hr) as Hb;
      pose proof (hand_card_nonneg cards index H Hr) as Hn;
      change (Znth index cards 0 <= 4) in Hb;
      change (0 <= Znth index cards 0) in Hn
  end.

Ltac lower_prefix :=
  match goal with
  | Hp : prefix_count ?cards ?i = 0, Hz : Znth ?i ?cards 0 = 0 |- _ =>
      rewrite prefix_count_succ by lia; change (card cards i = 0) in Hz; lia
  end.

Ltac pivot_start :=
  match goal with
  | Hhand : hand ?cards, Hnz : ?best <> 0, Hprefix : prefix_count ?cards ?i = 0,
    Hbest : ?best = prefix_count ?cards 15 |- best_after_rank_groups ?cards ?i ?best 1 =>
      rewrite Hbest; apply start_rank_groups; try assumption; try lia;
      pose proof (hand_card_nonneg cards i Hhand ltac:(lia)) as Hlo;
      first
        [ match goal with Hread : Znth i cards 0 <> 0 |- _ =>
              change (card cards i <> 0) in Hread; lia end
        | assert (i = 14) by lia;
          subst i;
          rewrite (prefix_count_succ cards 14) in Hbest by lia;
          lia ]
  end.

Ltac solve_phase_atoms :=
  lazymatch goal with
  | |- _ /\ _ => split; solve_phase_atoms
  | |- _ \/ _ => first [left; solve_phase_atoms | right; solve_phase_atoms]
  | |- _ -> _ => intro; solve_phase_atoms
  | |- _ => solve [assumption | reflexivity | lia]
  end.

Ltac simplify_phase_hypotheses :=
  repeat match goal with
    | H : _ \/ _ |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
  end;
  first [solve [exfalso; lia] | solve_phase_atoms].

Ltac phase_logic :=
  intros;
  lazymatch goal with |- _ <-> _ => split; intro | _ => idtac end;
  cbn [scanned_candidate] in *; repeat rewrite exclusive_prefix_next in *;
  unfold singleton_group, rocket, straight_candidate, straight, triple_wing, four_two_wings, pivot_touch in *;
  first
    [ solve [simplify_phase_hypotheses]
    | match goal with H : context[minimum_run_length ?count] |- _ =>
        let Hcases := fresh in
        assert (Hcases : count = 1 \/ count = 2 \/ count = 3) by lia;
        destruct Hcases as [Hcase|[Hcase|Hcase]]; subst count;
        cbn [minimum_run_length] in *;
        simplify_phase_hypotheses
      end ].


Ltac phase_preservation :=
  unfold best_after_rank_groups, best_after_run_prefix, best_after_triple_prefix,
    best_after_quad_prefix in *;
  match goal with
  | Hold : best_ok ?cards ?pivot ?best ?before |- best_ok ?cards ?pivot ?best ?after =>
      apply (best_ok_same_scan cards pivot best before after Hold);
      phase_logic
  | Hold : best_ok ?cards ?pivot ?old ?before,
    Hcandidate : candidate ?cards ?first ?last ?count ?a ?b ?w ?result
      |- best_ok ?cards ?pivot ?best ?after =>
      replace best with (Z.min old result) by
        first [rewrite Z.min_l by lia; reflexivity | rewrite Z.min_r by lia; reflexivity];
      apply (best_ok_consider_move cards pivot old before after first last count a b w result Hold);
      [ phase_logic | phase_logic | phase_logic | phase_logic | lia | exact Hcandidate ]
  end.

Ltac bounded_answers :=
  match goal with
  | Hhand : hand ?cards, Hmin : minimum ?cards ?x |- _ =>
      let Hb := fresh "Hanswer" in
      pose proof (minimum_hand_bounds cards x Hhand Hmin) as Hb;
      solve [lia | int_auto]
  end.

Ltac open_need :=
  unfold need;
  repeat match goal with
  | |- context [(?x <=? ?y)] =>
      first [rewrite (proj2 (Z.leb_le x y)) by lia | rewrite (proj2 (Z.leb_gt x y)) by lia]
  | |- context [(?x =? ?y)] =>
      first [rewrite (proj2 (Z.eqb_eq x y)) by lia | rewrite (proj2 (Z.eqb_neq x y)) by lia]
  end; cbn; lia.

Ltac array_split :=
  match goal with |- ?lhs |-- ?rhs =>
    lazymatch lhs with context [IntArray.full ?address ?size ?cards] =>
      lazymatch rhs with context [IntArray.missing_i address ?index 0 size cards] =>
        sep_apply_l_atomic (IntArray.full_split_to_missing_i address index size cards 0);
          [ apply dump_spatial_left; lia | first [solve[cancel] | sep_apply_l_atomic (store_int_undef_store_int (address + index * sizeof(INT)) (Znth index cards 0)); cancel] ]
      end
    end
  end.

Ltac array_rejoin :=
  match goal with |- ?lhs |-- ?rhs =>
    lazymatch lhs with context [IntArray.missing_i ?address ?index 0 ?size ?cards] =>
      lazymatch rhs with
      | context [IntArray.full address size (replace_Znth index ?value cards)] =>
         sep_apply_l_atomic (IntArray.missing_i_merge_to_full address index size value cards);
           [ apply dump_spatial_left; lia | cancel ]
      | context [IntArray.full address size cards] =>
         sep_apply_l_atomic (IntArray.missing_i_merge_to_full address index size (Znth index cards 0) cards);
           [ apply dump_spatial_left; lia
           | rewrite replace_Znth_Znth; [cancel|lia] ]
      end
    end
  end.

Ltac prefix_math :=
  first [
    match goal with
    | |- prefix_count ?h ?i = prefix_count ?h ?j => f_equal; lia
    | |- _ = prefix_count ?h (?index + 1) =>
       rewrite (prefix_count_succ h index) by lia; rewrite <- (eq_refl : Znth index h 0 = card h index); lia
    end
  | match goal with
    | H : hand ?h |- context[prefix_count ?h ?index] =>
       let Hp := fresh "Hupper" in
       let Hn := fresh "Hlower" in
       pose proof (prefix_count_bound h index H ltac:(lia)) as Hp;
       pose proof (prefix_count_nonneg h index H ltac:(lia)) as Hn;
       try card_bound;
       solve [lia | int_auto | change (_ <= 2147483647); lia | change (-2147483648 <= _); lia]
    end
  ].

Ltac checked_prefix_step :=
  unfold checked_move_prefix in *;
  intros index Hr;
  first [match goal with H : forall k : Z, _ |- _ => apply H; lia end |
         match goal with H : Znth ?r ?h 0 >= need ?r _ _ _ _ _ _ |- _ =>
            replace index with r by lia; exact H
         end |
         match goal with H : need ?r _ _ _ _ _ _ <= Znth ?r ?h 0 |- _ =>
            replace index with r by lia; exact H
         end |
         lia].

Ltac try_state_fact :=
  first [
     use_hand_size
   | solve [eapply restore_begin; use_hand_size]
   | solve [eapply restore_step; [use_hand_size|eassumption|lia|reflexivity]]
   | solve [eapply candidate_from_recursive_answer; [use_hand_size|eassumption|eassumption]]
   | match goal with H : try_restore_state ?old ?cur ?res ?pos ?lo ?hi ?q ?a ?b ?w
       |- ?cur = ?old =>
         replace pos with 15 in H by lia;
         exact (restore_complete old cur res lo hi q a b w ltac:(use_hand_size) H)
     end
   | match goal with H : try_subtract_state ?old ?cur ?pos ?lo ?hi ?q ?a ?b ?w
       |- ?cur = subtract_need ?old ?lo ?hi ?q ?a ?b ?w =>
         replace pos with 15 in H by lia;
         exact (prefix_applied_complete old cur lo hi q a b w (-1) H)
     end
   | solve [unfold try_subtract_state; apply prefix_applied_zero; use_hand_size]
   | solve [eapply subtracted_prefix_is_hand; eassumption]
   | match goal with H : try_subtract_state ?old ?cur ?pos ?lo ?hi ?q ?a ?b ?w
       |- try_subtract_state ?old (replace_Znth ?pos ?value ?cur) (?pos+1) ?lo ?hi ?q ?a ?b ?w =>
       change (prefix_applied old (replace_Znth pos value cur) (pos+1) lo hi q a b w (-1));
       eapply prefix_applied_step; [exact H|lia|];
       change (value = Znth pos cur 0 + (-1) * need pos lo hi q a b w); lia
     end
   | match goal with H : checked_move_prefix ?h ?pos ?lo ?hi ?q ?a ?b ?w
       |- feasible_candidate ?h ?lo ?hi ?q ?a ?b ?w =>
       intros index Hindex;
       split;
       [unfold need; destruct (lo <=? index), (index <=? hi), (index =? a), (index =? b); cbn; lia
       | apply H; lia]
     end
  ].


Ltac failed_move_certificate :=
  match goal with
  | H : Znth ?i ?h 0 < need ?i ?lo ?hi ?q ?a ?b ?w
    |- candidate ?h ?lo ?hi ?q ?a ?b ?w 24 =>
      unfold candidate; right; split;
      [ exists i; split; [lia|exact H] | reflexivity ]
  end.

Ltac final_answer :=
  first [
    match goal with
    | H : best_after_triple_prefix ?h ?p ?best ?rank 0 1 |- minimum ?h ?best =>
        replace rank with 13 in H by lia;
        exact (best_after_last_rank_is_minimum h p best ltac:(assumption) H)
    end
  | match goal with
    | H : prefix_count ?h ?rank = 0 |- minimum ?h 0 =>
        replace rank with 15 in H by lia; apply minimum_zero_hand; assumption
    | H : 0 = prefix_count ?h ?rank |- minimum ?h 0 =>
        replace rank with 15 in H by lia; apply minimum_zero_hand;
        [assumption|symmetry; exact H]
    end
  ].

Ltac restore_read_bound :=
  match goal with
  | Hst : try_restore_state ?old ?cur ?res ?pos ?lo ?hi ?q ?a ?b ?w,
    Hres : hand ?res |- context[Znth ?pos ?cur 0] =>
      let Hlen := fresh in let Hcarry := fresh in
      pose proof Hst as [_ [[_ [Hlen [_ Hcarry]]] _]];
      let Hi := fresh in assert (Hi : 0 <= pos < 15) by lia;
      specialize (Hcarry pos ltac:(lia));
      change (Znth pos cur 0 = Znth pos res 0) in Hcarry;
      let Hlo := fresh in let Hhi := fresh in
      pose proof (hand_card_nonneg res pos Hres Hi) as Hlo;
      pose proof (hand_card_upper4 res pos Hres Hi) as Hhi;
      change (0 <= Znth pos res 0) in Hlo;
      change (Znth pos res 0 <= 4) in Hhi;
      solve [lia | int_auto]
  end.


Ltac prove_rank_prefix :=
  match goal with
  | Hnz : prefix_count ?h 15 <> 0, Hj : prefix_count ?h ?p = 0
    |- best_after_rank_groups ?h ?p (prefix_count ?h 15) 1 =>
       apply start_rank_groups; try assumption; try lia;
       match goal with Hhand : hand h |- _ =>
         let Hnonneg := fresh in
         pose proof (hand_card_nonneg h p Hhand ltac:(lia)) as Hnonneg;
         first
           [ match goal with Hread : Znth p h 0 <> 0 |- _ =>
                change (card h p <> 0) in Hread; lia end
           | assert (p = 14) by lia; subst p;
             let Hlast := fresh in
             pose proof (prefix_count_succ h 14 ltac:(lia)) as Hlast;
             change (prefix_count h 15 = prefix_count h 14 + card h 14) in Hlast;
             lia ]
       end
  end.


Ltac actual_run_length :=
  unfold minimum_run_length in *;
  repeat match goal with
  | |- context[(?x =? ?y)] =>
    first [rewrite (proj2 (Z.eqb_eq x y)) by lia |
           rewrite (proj2 (Z.eqb_neq x y)) by lia]
  end; reflexivity.

Ltac project_subtracted_hand :=
  match goal with
  | Hold : hand ?old, Hfit : feasible_candidate ?old ?lo ?hi ?q ?a ?b ?w,
    Hsub : try_subtract_state ?old ?cur ?pos ?lo ?hi ?q ?a ?b ?w
    |- context[replace_Znth ?pos (Znth ?pos ?cur 0 - need ?pos ?lo ?hi ?q ?a ?b ?w) ?cur] =>
        let Hnew := fresh in
        pose proof (subtract_step_hand old cur pos lo hi q a b w Hold Hfit Hsub ltac:(lia)) as Hnew;
        first [exact Hnew | unfold hand in Hnew; tauto]
  end.


Ltac machine_limits :=
  first [change (_ <= 2147483647); lia | change (-2147483648 <= _); lia].

Ltac hand_prefix_integer :=
  match goal with Hhand : hand ?h |- context[prefix_count ?h ?index] =>
    let Hcount := fresh in
    let Hnonnegative := fresh in
    pose proof (prefix_count_bound h index Hhand ltac:(lia)) as Hcount;
    pose proof (prefix_count_nonneg h index Hhand ltac:(lia)) as Hnonnegative;
    card_bound;
    machine_limits
  end.

Ltac checked_loop_integer :=
  match goal with Hchecked : checked_move_prefix ?h ?rank ?lo ?hi ?q ?a ?b ?w
    |- checked_move_prefix ?h (?rank+1) ?lo ?hi ?q ?a ?b ?w =>
      apply checked_move_prefix_next; [exact Hchecked|];
      change (need rank lo hi q a b w <= Znth rank h 0); lia
  end.


Ltac chosen_run_step :=
  match goal with
  | Hbefore : best_after_run_prefix ?h ?p ?old ?q ?lo ?hi,
    Hd : candidate ?h ?lo ?hi ?q (-1) (-1) 0 ?value
    |- best_after_run_prefix ?h ?p ?answer ?q ?lo (?hi+1) =>
        replace answer with (Z.min old value) by
          first [rewrite Z.min_l by lia; reflexivity |
                 rewrite Z.min_r by lia; reflexivity];
        apply (best_consider_run h p old q lo hi (minimum_run_length q) value);
        first [exact Hbefore | exact Hd | reflexivity | lia]
  end.

Ltac chosen_quad_step :=
  match goal with
  | Hbefore : best_after_quad_prefix ?h ?p ?old ?body ?a ?b ?w,
    Hd : candidate ?h ?body ?body 4 ?a ?b ?w ?value
    |- best_after_quad_prefix ?h ?p ?answer ?body ?a ?b (?w+1) =>
        replace answer with (Z.min old value) by
          first [rewrite Z.min_l by lia; reflexivity |
                 rewrite Z.min_r by lia; reflexivity];
        apply (best_consider_quad h p old body a b w value);
        first [exact Hbefore | exact Hd | lia]
  end.

Ltac chosen_scan_fact :=
  first [
    solve [eapply best_enter_run_row; first [eassumption|reflexivity|lia]]
  | solve [
      match goal with
      | H : best_after_triple_prefix ?h ?pivot ?best ?body ?attachment 1
        |- best_after_quad_prefix ?h ?pivot ?best ?body 0 0 1 =>
          replace attachment with 15 in H by lia;
          exact (best_enter_quad_scan h pivot best body H)
      end]
  | solve [chosen_run_step]
  | solve [chosen_quad_step]
  | solve [eapply best_quad_skip_pivot; first [eassumption|lia]]
  ].


Ltac solve_fact :=
  solve [
     assumption | reflexivity | lia | int_auto
   | hand_prefix_integer | checked_loop_integer | prefix_math | try_state_fact | checked_prefix_step | prove_rank_prefix | actual_run_length | project_subtracted_hand | failed_move_certificate | final_answer | restore_read_bound
   | apply prefix_count_zero
   | timeout 2 (card_bound; first [lia | int_auto])
   | timeout 2 bounded_answers
   | timeout 2 open_need
   | timeout 3 lower_prefix
   | timeout 3 pivot_start
   | chosen_scan_fact
   | timeout 3 phase_preservation
   | eapply best_after_last_rank_is_minimum; eassumption
   | apply minimum_zero_hand; [assumption|lia]
   | apply candidate_prefix_complete; [unfold try_params; repeat split; lia| eassumption]
   | unfold checked_move_prefix; intros; lia
   | unfold candidate; right; split; [eexists; split; [lia|eassumption]|reflexivity]
   ].

Ltac spatial_fact :=
  try match goal with H : try_restore_state ?old ?cur ?res ?rank ?lo ?hi ?q ?a ?b ?w |- _ =>
    let Hshape := fresh in assert (Hshape : cur = old) by (apply (restore_complete old cur res lo hi q a b w); [use_hand_size | replace 15 with rank by lia; exact H]); rewrite Hshape
  end;
  first [solve [cancel] | solve [array_split] | solve [array_rejoin] ].

Ltac select_array_witness :=
  match goal with
  | |- ?lhs |-- EX _ : list Z, _ =>
    lazymatch lhs with context [IntArray.full ?p ?size ?cards] =>
       apply exp_right_exists; exists cards
    end
  end.


Ltac identical_call_spec :=
  match goal with
  | |- ?P |-- ?P ** ?W =>
      eapply derivable1_trans with (y := P ** emp);
      [ rewrite sepcon_emp_equiv; apply derivable1_refl
      | apply derivable1_sepcon_mono; [ apply derivable1_refl | ];
        Intros_r value;
        apply derivable1s_wand_sepcon_adjoint; elim_emp; apply derivable1_refl ]
  end.


Ltac solve_leaves :=
  repeat first
    [ solve [apply dump_spatial_left; solve_fact]
    | solve [solve_fact]
    | select_array_witness
    | solve [identical_call_spec]
    | apply _derivable1_andp_intros
    | solve [spatial_fact]
    ].

Ltac simplify_generated :=
  cbn [poly_store poly_undef_store];
  repeat match goal with
    | H : ?x = ?y |- _ =>
       first [is_var x; subst x | is_var y; subst y]
    end;
  repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    end.

Ltac prove_code_vc :=
  try Unfold;
  first
    [ solve [right; intros; simplify_generated; solve_leaves]
    | solve [first [left | idtac]; intros; simplify_generated; solve_leaves]
    | solve [timeout 3 (LLM_pre_process ltac:(solve_fact); solve_leaves)]
    ].
