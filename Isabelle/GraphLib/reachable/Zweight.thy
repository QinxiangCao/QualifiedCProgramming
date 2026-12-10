theory Zweight
  imports path_basic "MaxMinLib.MaxMin_Interface"
begin

locale EdgeWeight = fixes weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"

context EdgeWeight
begin
definition nonnegative_edges :: "'g \<Rightarrow> bool" where
  "nonnegative_edges g \<longleftrightarrow> (\<forall>e. Z_op_le (Some 0) (weight g e))"
end

definition Zlist_sum :: "int option list \<Rightarrow> int option" where
  "Zlist_sum xs = foldr Z_op_plus xs (Some 0)"

lemma Zlist_sum_cons: "Zlist_sum (a # l) = Z_op_plus a (Zlist_sum l)"
  by (simp add: Zlist_sum_def)

lemma Zlist_sum_app: "Zlist_sum (l1 @ l2) = Z_op_plus (Zlist_sum l1) (Zlist_sum l2)"
proof (induction l1)
  case Nil then show ?case by (cases "Zlist_sum l2") (simp_all add: Zlist_sum_def Z_op_plus_def)
next
  case (Cons a l1)
  then show ?case
    by (cases a; cases "Zlist_sum l1"; cases "Zlist_sum l2")
      (simp_all add: Zlist_sum_cons Z_op_plus_def algebra_simps)
qed

locale WeightedPath_Operations = Path_Operations pg pd + EdgeWeight weight
  for pg :: "('g, 'v, 'e) graph_data" and pd :: "('g, 'v, 'e, 'p) path_data"
    and weight :: "'g \<Rightarrow> 'e \<Rightarrow> int option"
begin

definition path_weight :: "'g \<Rightarrow> 'p \<Rightarrow> int option" where
  "path_weight g p = Zlist_sum (map (weight g) (edge_in_path p))"

definition min_weight_path :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> 'p \<Rightarrow> bool" where
  "min_weight_path g u v p \<longleftrightarrow>
    min_object_of_subset Z_op_le (\<lambda>q. is_path g q u v) (path_weight g) p"

definition min_weight_distance :: "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> int option \<Rightarrow> bool" where
  "min_weight_distance g u v z \<longleftrightarrow>
    min_value_of_subset_with_default Z_op_le (\<lambda>q. is_path g q u v) (path_weight g) None z"

definition min_weight_path_in_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> 'p \<Rightarrow> bool" where
  "min_weight_path_in_vset g u v vset p \<longleftrightarrow>
    min_object_of_subset Z_op_le (\<lambda>q. is_path_through_vset g q u v vset) (path_weight g) p"

definition min_weight_distance_in_vset ::
  "'g \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> ('v \<Rightarrow> bool) \<Rightarrow> int option \<Rightarrow> bool" where
  "min_weight_distance_in_vset g u v vset z \<longleftrightarrow>
    min_value_of_subset_with_default Z_op_le (\<lambda>q. is_path_through_vset g q u v vset) (path_weight g) None z"

end
end
