theory Automation_Test
  imports AUXLib.int_auto AUXLib.VMap
begin

lemma var_destruct_contract:
  fixes x y :: var
  shows "x = y \<or> x \<noteq> y"
  by (var_destruct x y; auto)

lemma var_destruct_preserves_goal:
  fixes x y :: var
  assumes keep: P
  shows P
  apply (var_destruct x y)
  apply (rule keep)
  apply (rule keep)
  done

lemma var_destruct_branch_order:
  fixes x y :: var
  assumes equal: "x = y \<Longrightarrow> P"
    and unequal: "x \<noteq> y \<Longrightarrow> P"
  shows P
  apply (var_destruct x y)
  apply (rule equal; assumption)
  apply (rule unequal; assumption)
  done

lemma var_destruct_branch_contract:
  fixes x y :: var
  assumes equal_case: "x = y \<Longrightarrow> P"
    and different_case: "x \<noteq> y \<Longrightarrow> P"
  shows P
  by (var_destruct x y; use equal_case different_case in auto)

lemma int_auto_base_contract:
  fixes x :: int
  assumes "0 \<le> x" "x \<le> 10"
  shows "x + 1 \<le> 11"
  using assms by (int_auto_base)

lemma int_auto_H_contract:
  fixes x y :: int
  assumes range: "Int64.min_signed \<le> x" "x \<le> Int64.max_signed"
    and H: "Int64.add (Int64.repr x) (Int64.repr 0) = Int64.repr y"
  shows "Int64.add (Int64.repr x) (Int64.repr 0) = Int64.repr y"
  using H by (int_auto_H)

lemma int_auto_H_conjunction_split_contract:
  assumes H: "(P \<and> Q) \<and> R"
    and finish: "P \<Longrightarrow> Q \<Longrightarrow> R \<Longrightarrow> S"
  shows S
  apply int_auto_H
  apply (rule finish)
  apply assumption
  apply assumption
  apply assumption
  done

lemma int_auto_H_noop_contract:
  shows "P \<or> \<not> P"
  apply int_auto_H
  by blast

ML \<open>
  (* These are subgoal premises, not ambient Isar assumptions. The latter
     have a separate normalization path and would mask a skipped conjE step. *)
  val initial = Goal.init @{cprop "P \<and> Q \<Longrightarrow> R"};
  val result = (case Seq.pull (AUX_Int_Auto.int_auto_H_tac @{context} initial) of
      SOME (st, _) => st
    | NONE => error "int_auto_H failed on a conjunction premise");
  val goal = Thm.term_of (Thm.cprem_of result 1);
  val expected = map Thm.term_of [@{cprop P}, @{cprop Q}];
  val _ = if Thm.nprems_of result = 1 andalso
      eq_list (op aconv) (Logic.strip_assums_hyp goal, expected) andalso
      Logic.strip_assums_concl goal aconv Thm.term_of @{cprop R}
    then () else error "int_auto_H failed ordered conjunction normalization";
\<close>

lemma int_auto_contract:
  fixes x :: int
  assumes "Int64.min_signed \<le> x" "x \<le> Int64.max_signed"
  shows "-9223372036854775808 \<le> x \<and> x \<le> 9223372036854775807"
  using assms by (int_auto)

lemma int_auto_repr_contract:
  fixes z :: int
  assumes "Int64.min_signed \<le> z" "z \<le> Int64.max_signed"
  shows "Int64.signed (Int64.repr z) = z"
  using assms by (int_auto)

lemma int_auto_notation_contract:
  fixes x y :: int
  assumes "x \<le> y"
  shows "x \<le> y + 1"
  using assms by (int_auto_notation)

lemma int_auto_expected_failure:
  assumes H: "x * x = (0::int)"
  shows "x * x = 0"
  apply (fails int_auto)
  apply (rule H)
  done

end
