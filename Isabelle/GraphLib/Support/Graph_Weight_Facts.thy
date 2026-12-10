theory Graph_Weight_Facts
  imports epath
begin

lemma isabelle_Z_min_default_iff:
  "min_value_of_subset_with_default Z_op_le P f None z \<longleftrightarrow>
    (\<forall>p. P p \<longrightarrow> Z_op_le z (f p)) \<and> (z = None \<or> (\<exists>p. P p \<and> f p = z))"
  unfolding MaxMin.min_value_of_subset_with_default_def MaxMin.min_value_of_subset_def
    MaxMin.min_object_of_subset_def by (blast intro: Z_op_le_none_r)

lemma isabelle_Z_min_default_transport:
  assumes L: "\<forall>p. P p \<longrightarrow> (\<exists>q. Q q \<and> Z_op_le (f q) (f p))"
    and R: "\<forall>q. Q q \<longrightarrow> (\<exists>p. P p \<and> Z_op_le (f p) (f q))"
  shows "min_value_of_subset_with_default Z_op_le P f None d \<longleftrightarrow>
    min_value_of_subset_with_default Z_op_le Q f None d"
proof
  assume A: "min_value_of_subset_with_default Z_op_le P f None d"
  show "min_value_of_subset_with_default Z_op_le Q f None d"
    by (rule MaxMin.min_default_eq_forward[OF Z_op_le_TotalOrder A]) (fact L, fact R)
next
  assume A: "min_value_of_subset_with_default Z_op_le Q f None d"
  show "min_value_of_subset_with_default Z_op_le P f None d"
    by (rule MaxMin.min_default_eq_forward[OF Z_op_le_TotalOrder A]) (fact R, fact L)
qed

end
