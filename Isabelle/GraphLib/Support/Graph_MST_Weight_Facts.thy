theory Graph_MST_Weight_Facts
  imports Graph_Cycle_Facts
begin

context TotalWeight_Operations
begin

lemma isabelle_edge_sum_mset:
  assumes P: "mset xs = mset ys"
  shows "foldr Z_op_plus (map (weight r) xs) (Some 0) = foldr Z_op_plus (map (weight r) ys) (Some 0)"
proof -
  have COMM: "\<And>x y z. Z_op_plus (weight r x) (Z_op_plus (weight r y) z) =
    Z_op_plus (weight r y) (Z_op_plus (weight r x) z)"
    by (case_tac "weight r x"; case_tac "weight r y"; case_tac z)
      (simp_all add: Z_op_plus_def algebra_simps)
  interpret F: comp_fun_commute "\<lambda>e. Z_op_plus (weight r e)"
    by unfold_locales (rule ext, simp only: comp_apply, rule COMM)
  have EQ: "\<And>xs. foldr Z_op_plus (map (weight r) xs) (Some 0) =
    fold_mset (\<lambda>e. Z_op_plus (weight r e)) (Some 0) (mset xs)"
  proof -
    fix xs show "foldr Z_op_plus (map (weight r) xs) (Some 0) =
      fold_mset (\<lambda>e. Z_op_plus (weight r e)) (Some 0) (mset xs)"
      by (induction xs) (simp_all add: F.fold_mset_add_mset)
  qed
  show ?thesis using P by (simp add: EQ)
qed

lemma isabelle_edge_sum_none:
  assumes IN: "a \<in> set xs" and NONE: "weight r a = None"
  shows "foldr Z_op_plus (map (weight r) xs) (Some 0) = None"
  using IN
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons e xs)
  show ?case
  proof (cases "a = e")
    case True then show ?thesis using NONE by (simp add: Z_op_plus_def)
  next
    case False then have "a \<in> set xs" using Cons.prems by simp
    then show ?thesis using Cons.IH by (simp add: Z_op_plus_def split: option.splits)
  qed
qed

lemma isabelle_total_weight_none:
  "a \<in> set (bijective_listE g) \<Longrightarrow> weight r a = None \<Longrightarrow> total_weight r g = None"
  unfolding total_weight_def by (rule isabelle_edge_sum_none)

lemma isabelle_total_weight_addEdge:
  fixes pg :: "('g, 'v, 'e) graph_data" and gvalid :: "'g \<Rightarrow> bool"
  assumes EL: "EListBijective pg gvalid bijective_listE" and G1: "gvalid g1" and G2: "gvalid g2"
    and N: "\<not> graph_basic.evalid pg g1 e" and ADD: "addEdge pg pg g1 g2 u v e"
  shows "total_weight r g2 = Z_op_plus (weight r e) (total_weight r g1)"
proof -
  interpret EL: EListBijective pg gvalid bijective_listE by fact
  have P: "mset (bijective_listE g2) = mset (e # bijective_listE g1)"
    by (rule Graph.addEdge_elist_permutation[OF ADD N EL.bijective_listE_NoDup[OF G1] _ EL.bijective_listE_NoDup[OF G2]])
      (use EL.bijective_edges[OF G1] EL.bijective_edges[OF G2] in auto)
  show ?thesis unfolding total_weight_def using isabelle_edge_sum_mset[OF P, where r=r] by simp
qed
end

lemma isabelle_option_weight_exchange:
  assumes LE: "Z_op_le we wa" and EQ: "Z_op_plus we wy = Z_op_plus wa wi"
    and INF: "wa = None \<Longrightarrow> wy = None"
  shows "Z_op_le wi wy"
  using assms by (cases wa; cases we; cases wy; cases wi;
    auto simp: Z_op_le_def Z_op_plus_def; linarith)

end
