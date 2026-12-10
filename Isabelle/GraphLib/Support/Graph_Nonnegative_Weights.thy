theory Graph_Nonnegative_Weights
  imports Graph_Weight_Facts
begin

lemma isabelle_Z_min_default_exists:
  fixes f :: "'a \<Rightarrow> int option"
  assumes NN: "\<And>p. P p \<Longrightarrow> Z_op_le (Some 0) (f p)"
  shows "\<exists>z. min_value_of_subset_with_default Z_op_le P f None z"
proof (cases "\<exists>p n. P p \<and> f p = Some n")
  case NO: False
  have ALL: "\<And>p. P p \<Longrightarrow> f p = None"
  proof -
    fix p assume P: "P p"
    show "f p = None" using NO P by (cases "f p") auto
  qed
  have "min_value_of_subset_with_default Z_op_le P f None None"
    using ALL by (auto simp: isabelle_Z_min_default_iff Z_op_none_le_iff)
  then show ?thesis by blast
next
  case True
  then obtain p0 n0 where P0: "P p0" and F0: "f p0 = Some n0" by blast
  have N0: "0 \<le> n0" using NN[OF P0] F0 by (simp add: Z_op_le_def)
  let ?Q = "\<lambda>n::nat. \<exists>p. P p \<and> f p = Some (int n)"
  have Q0: "?Q (nat n0)" by (intro exI[where x=p0] conjI) (rule P0, use F0 N0 in simp)
  have EX: "\<exists>n. ?Q n" using Q0 by blast
  have "?Q (LEAST n. ?Q n)" by (rule LeastI_ex[OF EX])
  then obtain pm where PM: "P pm" and FM: "f pm = Some (int (LEAST n. ?Q n))" by blast
  have LOWER: "\<forall>p. P p \<longrightarrow> Z_op_le (Some (int (LEAST n. ?Q n))) (f p)"
  proof (intro allI impI)
    fix p assume P: "P p"
    show "Z_op_le (Some (int (LEAST n. ?Q n))) (f p)"
    proof (cases "f p")
      case None then show ?thesis by (simp add: Z_op_le_none_r)
    next
      case (Some n)
      have N: "0 \<le> n" using NN[OF P] Some by (simp add: Z_op_le_def)
      have Q: "?Q (nat n)" by (intro exI[where x=p] conjI) (rule P, use Some N in simp)
      have L: "(LEAST n. ?Q n) \<le> nat n" by (rule Least_le) (rule Q)
      have I: "int (LEAST n. ?Q n) \<le> n" using L N by simp
      show ?thesis using Some I by (simp add: Z_op_le_def)
    qed
  qed
  have "min_value_of_subset_with_default Z_op_le P f None (Some (int (LEAST n. ?Q n)))"
    using LOWER PM FM by (auto simp: isabelle_Z_min_default_iff)
  then show ?thesis by blast
qed

end
