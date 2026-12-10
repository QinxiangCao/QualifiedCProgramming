theory ListInductive
  imports "./Positional"
begin

text \<open>
  Mirror of @{path "../../../Rocq/listlib/Base/Inductive.v"}.
  The theory name has the smallest necessary qualification because Isabelle/HOL
  already uses the name \<open>Inductive\<close> internally.
  Rocq source SHA-256: eb7b3f06ec1a075f9c2558c9d0c38230daf964a02da8caaef48876465d0574a8.
\<close>

lemma list_snoc_destruct:
  "xs = [] \<or> (\<exists>a ys. xs = ys @ [a])"
  by (cases xs rule: rev_cases; auto)

lemma app_eq_app:
  assumes "l1 @ l2 = l3 @ l4"
  shows "(\<exists>m. l1 = l3 @ m \<and> l4 = m @ l2) \<or>
         (\<exists>m. l3 = l1 @ m \<and> l2 = m @ l4)"
  using assms by (auto simp: append_eq_append_conv2)

end
