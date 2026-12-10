theory GraphField3D_proof_manual
  imports GraphField3D_goal GraphField3D_proof_auto "Strategy_array3.array3_strategy_proof" "Strategy_array2.array2_strategy_proof"
begin

context
begin
interpretation rules?: QCP32BE_Rules by unfold_locales
interpretation vc: GraphField3D_goal.GraphField3D_goal_Operations by unfold_locales
unbundle qcp_sac

unbundle qcp_integer_notation
unbundle qcp_c_notation
unbundle qcp_typed_store

lemma proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1: "vc.touch_graph_plane_partial_solve_wit_1_pure_split_goal_1"
  unfolding DerivedNamesSig.derivable1_def
  apply (intro allI impI)
  subgoal premises H for cubes box layer d h
  proof -
    let ?p = "&(box # ''GraphBox'' ->ₛ ''graph'')"
    obtain hc where P: "hc \<in> rules.IntArray3.full ?p 2 3 4 cubes"
      using H unfolding DerivedNamesSig.sepcon_def by blast
    have B: "0 \<le> layer" "layer < 2" "Zlength cubes = 2"
      using H by auto
    have E: "Znth layer cubes d = Znth layer cubes []"
      by (rule Znth_indep; use B in argo)
    have SP: "hc \<in> DerivedNamesSig.sepcon FunAssertion.SL.join
        (rules.IntArray2.full (rules.IntArray3.plane_addr ?p 3 4 layer) 3 4
          (Znth layer cubes []))
        (rules.IntArray3.missing_i ?p layer 0 2 3 4 cubes)"
      using rules.IntArray3.full_split_to_missing_i[
        where x="?p" and m=3 and k=4 and planes=cubes, OF B(1,2)] P
      unfolding DerivedNamesSig.derivable1_def by blast
    obtain hp where PP: "hp \<in> rules.IntArray2.full
        (rules.IntArray3.plane_addr ?p 3 4 layer) 3 4 (Znth layer cubes [])"
      using SP unfolding DerivedNamesSig.sepcon_def by blast
    have L: "Zlength (Znth layer cubes []) = 3"
      using rules.IntArray2.full_Zlength[
        where x="rules.IntArray3.plane_addr ?p 3 4 layer" and n=3 and m=4
          and rows="Znth layer cubes []"] PP
      unfolding DerivedNamesSig.derivable1_def DerivedNamesSig.coq_prop_def
      by (auto split: if_splits)
    show ?thesis using L E
      unfolding DerivedNamesSig.coq_prop_def by simp
  qed
  done

lemma proof_of_touch_graph_plane_partial_solve_wit_1_pure [GraphField3D_goal_vc_proofs]: "vc.touch_graph_plane_partial_solve_wit_1_pure"
  by (rule disjI2; rule proof_of_touch_graph_plane_partial_solve_wit_1_pure_split_goal_1)

end

end
