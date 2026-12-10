theory Bool
  imports Main
begin

lemma andb_true_left_true:
  "b1 \<and> b2 \<Longrightarrow> b1"
  by simp

lemma andb_true_right_true:
  "b1 \<and> b2 \<Longrightarrow> b2"
  by simp

end
