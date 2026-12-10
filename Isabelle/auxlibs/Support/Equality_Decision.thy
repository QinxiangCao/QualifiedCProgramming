theory Equality_Decision
  imports Main
begin

text \<open>
  A computational equality decision is explicit in Rocq.  Keeping it as a
  value is important: two clients over the same HOL carrier may select
  different algorithms, while correctness is recorded separately.
\<close>

record 'a eq_decision =
  eq_dec :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

definition eq_decision_valid :: "'a eq_decision \<Rightarrow> bool" where
  "eq_decision_valid D \<longleftrightarrow> (\<forall>x y. eq_dec D x y \<longleftrightarrow> x = y)"

locale EqDec_Operations =
  fixes D :: "'a eq_decision"

locale EqDec = EqDec_Operations D
  for D :: "'a eq_decision" +
  assumes eq_dec_correct: "eq_dec D x y \<longleftrightarrow> x = y"
begin

lemma valid: "eq_decision_valid D"
  using eq_dec_correct by (simp add: eq_decision_valid_def)

end


definition equal_eq_decision :: "'a::equal eq_decision" where
  "equal_eq_decision = \<lparr>eq_dec = HOL.equal\<rparr>"

lemma equal_eq_decision_valid [simp]:
  "eq_decision_valid (equal_eq_decision :: 'a::equal eq_decision)"
  by (simp add: eq_decision_valid_def equal_eq_decision_def equal_eq)

interpretation HOL_Equal_EqDec:
  EqDec "equal_eq_decision :: 'a::equal eq_decision"
proof
  fix x y
  show "eq_dec (equal_eq_decision :: 'a eq_decision) x y \<longleftrightarrow> x = y"
    by (simp add: equal_eq_decision_def equal_eq)
qed

end
