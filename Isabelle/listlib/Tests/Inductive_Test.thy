theory Inductive_Test
  imports ListLib.ListInductive
begin

lemma snoc_empty_example:
  "([] :: int list) = [] \<or> (\<exists>a xs. [] = xs @ [a])"
  by simp

lemma snoc_nonempty_example:
  "[(1::int), 2, 3] = [] \<or> (\<exists>a xs. [(1::int), 2, 3] = xs @ [a])"
  by auto

lemma append_left_prefix_example:
  obtains m where "([1] :: int list) = [1] @ m" "[2, 3] = m @ [2, 3]"
  using app_eq_app[of "[1]" "[2,3]" "[1]" "[2,3]"] by auto

lemma append_right_prefix_example:
  obtains m where "([1,2] :: int list) = [1] @ m" "[2,3] = m @ [3]"
  by (rule that[of "[2]"]; simp)

end
