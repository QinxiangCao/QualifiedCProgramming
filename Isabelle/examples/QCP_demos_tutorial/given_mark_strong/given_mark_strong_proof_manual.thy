theory given_mark_strong_proof_manual
  imports given_mark_strong_goal given_mark_strong_proof_auto

  given_mark_strong_proof_lib
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: given_mark_strong_goal.given_mark_strong_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_1: "vc.given_from_of_two_marked_calls_safety_wit_1_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto dest!: shift_bounds__two_call_bounds(2); linarith)

lemma proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_2: "vc.given_from_of_two_marked_calls_safety_wit_1_split_goal_2"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
  by (auto dest!: shift_bounds__two_call_bounds(1); linarith)

lemma proof_of_bounded_power_of_two_return_wit_1 [given_mark_strong_goal_vc_proofs]: "vc.bounded_power_of_two_return_wit_1"
  unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def
    DerivedNamesSig.coq_prop_def DerivedNamesSig.exp_def
  apply (rule disjI1)
  apply (intro allI impI)
  apply (rule CollectI)
  apply (rule exI[where x="3::int"])
  by (simp add: qcp_shiftl_nonnegative)

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_given_of_marked_call_entail_wit_2__named_migration: "(
(\<forall> (retval::int) (t::int).
      (((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      (0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  (&(''x'') # INT |-> (qcp_shiftl 1 (t + 2)))) |-- (  EX u::int.
  \<lceil>((qcp_shiftl 1 u) = (qcp_shiftl 1 u))\<rceil>\<^sub>p &&
  \<lceil>(u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(0 < t)\<rceil>\<^sub>p &&
  \<lceil>(t < 10)\<rceil>\<^sub>p &&
  \<lceil>(retval = (qcp_shiftl 1 (t + 2)))\<rceil>\<^sub>p
  &&  (&(''x'') # INT |-> (qcp_shiftl 1 u))))))) \<or>
(
(\<forall> (retval::int) (t::int).
      ((0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX u::int.
  \<lceil>((qcp_shiftl 1 (t + 2)) = (qcp_shiftl 1 u))\<rceil>\<^sub>p &&
  \<lceil>(u >= 2)\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI1)
  apply (intro allI)
  subgoal for retval t
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto intro!: exI[where x="t + 2"]; linarith)
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_given_of_marked_call_return_wit_1__named_migration: "(
(\<forall> (retval::int) (t::int) (u_2::int).
      (((qcp_shiftl 1 u_2) = (qcp_shiftl 1 u_2)) \<longrightarrow>
      (u_2 >= 2) \<longrightarrow>
      (0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX u::int.
  \<lceil>((qcp_shiftl 1 u_2) = (qcp_shiftl 1 u))\<rceil>\<^sub>p &&
  \<lceil>(u >= 2)\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (retval::int) (t::int) (u_2::int).
      ((u_2 >= 2) \<longrightarrow>
      (0 < t) \<longrightarrow>
      (t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX u::int.
  \<lceil>((qcp_shiftl 1 u_2) = (qcp_shiftl 1 u))\<rceil>\<^sub>p &&
  \<lceil>(u >= 2)\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI1)
  apply (intro allI)
  subgoal for retval t u_2
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by (auto intro!: exI[where x=u_2])
  done

lemma proof_of_given_from_of_two_marked_calls_safety_wit_1 [given_mark_strong_goal_vc_proofs]: "vc.given_from_of_two_marked_calls_safety_wit_1"
  apply (rule disjI2)
  apply (intro allI impI)
  subgoal premises H for first_t second_t retval retval_2
  proof -
    note U = proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_1[THEN spec[where x=first_t], THEN spec[where x=second_t], THEN spec[where x=retval], THEN spec[where x=retval_2]]
    note L = proof_of_given_from_of_two_marked_calls_safety_wit_1_split_goal_2[THEN spec[where x=first_t], THEN spec[where x=second_t], THEN spec[where x=retval], THEN spec[where x=retval_2]]
    show ?thesis using U L H
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.andp_def by blast
  qed
  done

(* Original complete proposition and proof, retained in this layout context. *)
lemma legacy_given_from_of_two_marked_calls_return_wit_1__named_migration: "(
(\<forall> (retval::int) (first_t::int) (retval_2::int) (second_t::int).
      (((qcp_shiftl 1 (second_t + 2)) = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX second_u::int. EX first_u::int.
  \<lceil>(first_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(second_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) = ((qcp_shiftl 1 first_u) + (qcp_shiftl 1 second_u)))\<rceil>\<^sub>p
  &&  emp))))) \<or>
(
(\<forall> (retval::int) (first_t::int) (retval_2::int) (second_t::int).
      ((0 < second_t) \<longrightarrow>
      (second_t < 10) \<longrightarrow>
      (retval_2 = (qcp_shiftl 1 (second_t + 2))) \<longrightarrow>
      (0 < first_t) \<longrightarrow>
      (first_t < 10) \<longrightarrow>
      (retval = (qcp_shiftl 1 (first_t + 2))) \<longrightarrow>
      ((  TT && emp ) |-- (  EX second_u::int. EX first_u::int.
  \<lceil>(first_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(second_u >= 2)\<rceil>\<^sub>p &&
  \<lceil>(((qcp_shiftl 1 (first_t + 2)) + (qcp_shiftl 1 (second_t + 2))) = ((qcp_shiftl 1 first_u) + (qcp_shiftl 1 second_u)))\<rceil>\<^sub>p
  &&  emp)))))"
  apply (rule disjI1)
  apply (intro allI)
  subgoal for retval first_t retval_2 second_t
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    apply (simp only: mem_Collect_eq)
    apply (intro impI allI)
    apply (rule exI[where x="second_t + 2"])
    apply (rule exI[where x="first_t + 2"])
    by (auto; linarith)
  done
(* Covered by the current generated auto proof; retained for migration history.
lemma current_given_from_of_two_marked_calls_return_wit_1__named_migration: "vc.given_from_of_two_marked_calls_return_wit_1"

  apply (intro allI)
  subgoal for first_t second_t retval retval_2
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    apply (simp only: mem_Collect_eq)
    apply (intro impI allI)
    apply (rule exI[where x="first_t + 2"])
    apply (rule exI[where x="second_t + 2"])
    by (auto; linarith)
  done
*)

(* Covered by the current generated auto proof; retained for migration history.
lemma current_given_of_marked_call_entail_wit_2__named_migration: "vc.given_of_marked_call_entail_wit_2"

  apply (intro allI)
  subgoal for t retval
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def
    by (auto intro!: exI[where x="t + 2"]; linarith)
  done
*)


(* Covered by the current generated auto proof; retained for migration history.
lemma current_given_of_marked_call_return_wit_1__named_migration: "vc.given_of_marked_call_return_wit_1"

  apply (intro allI)
  subgoal for t retval u_2
    unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.exp_def
      DerivedNamesSig.andp_def DerivedNamesSig.coq_prop_def DerivedNamesSig.truep_def
    by (auto intro!: exI[where x=u_2])
  done
*)



end

end
