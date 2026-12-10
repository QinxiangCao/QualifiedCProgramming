theory P006_38A_army_proof_lib
  imports P006_38A_army_goal
begin


(* Original complete propositions and proofs retained after split retirement. *)
context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: P006_38A_army_goal.P006_38A_army_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma legacy_solver_entail_wit_1_split_goal_2__named_migration: "(\<forall> (years::(int list)) (a_pre::int) (b_pre::int).
      ((2 <= ((Zlength years) + 1)) \<longrightarrow>
      (((Zlength years) + 1) <= 100) \<longrightarrow>
      (\<forall> idx_2::int. (((0 <= idx_2) & (idx_2 < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx_2 years 0)) & ((Znth idx_2 years 0) <= 100)))) \<longrightarrow>
      (1 <= a_pre) \<longrightarrow>
      (a_pre < b_pre) \<longrightarrow>
      (b_pre <= ((Zlength years) + 1)) \<longrightarrow>
      (\<forall> idx::int. (((0 <= idx) & (idx < (Zlength years))) \<longrightarrow> ((1 <= (Znth idx years 0)) & ((Znth idx years 0) <= 100))))))"
  apply (intro allI)
  apply (intro impI)
  apply assumption
  done


end

end
